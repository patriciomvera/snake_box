import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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


namespace Packed33Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(44,true,true),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (44 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(47,true,true),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(47,true,false),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,true,true),(47,true,false),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,true,false),(47,true,false),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(0,true,true),(47,true,false),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(0,true,true),(47,true,false),(44,true,false),(22,true,true),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 638797008801739530532833755139) (leaf 13087334531)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 109411541508227) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180))) (.fork (leaf 14844413698051) (.fork (leaf 24740152582149) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25839664226311) (.fork (leaf 43433863553039) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015049) (leaf 97316510998665)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 30238247673863))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 84626873552489231146975240) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 6107127827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 15944730714125) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 127550160255335989672951942) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 1482805) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738221977645))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 35738356211759)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 56630151028807) (leaf 56629748359175))) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107668906121)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 121509793849541) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639123456720932223631502))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 134705007206611) (leaf 134704470319253)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 122610110882003))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15369789635) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 134705544192197) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 1941613) (.fork (leaf 62129722662957) (leaf 110016824868412175078228012))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 134705544077493) (.fork (leaf 2023543) (leaf 66528440279095)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255266907) (leaf 8255135803))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 139105067245805) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211023) (.fork (leaf 4292945) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4325721))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4506001) (.fork (leaf 4473239) (leaf 4407707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4473255))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4473267)) (.fork (leaf 4473271) (.fork (leaf 4424129) (leaf 4555201)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 483339) (.fork (leaf 1138747) (leaf 745483))) (.fork (leaf 1138779) (.fork (leaf 9664159760) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 9664421904) (.fork (leaf 9664552976) (leaf 483347))) (.fork (leaf 745491) (.fork (leaf 1204315) (leaf 876563)))) (.fork (.fork (leaf 942099) (.fork (leaf 483363) (leaf 1335355))) (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 11543470124)) (.fork (leaf 12080078900) (.fork (leaf 12080341044) (leaf 12214296630)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 13422362683) (.fork (leaf 14227767355) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 13423370312) (leaf 745539))) (.fork (leaf 1597531) (.fork (leaf 1597547) (leaf 13422518344)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 14227824724) (.fork (leaf 15033172059) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 16643981403) (.fork (leaf 16643981419) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 37716295688) (.fork (leaf 38924746820) (leaf 39595999320))) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5456529) (leaf 5538459)) (.fork (leaf 5620389) (.fork (leaf 46847615557) (leaf 5800635)))) (.fork (.fork (leaf 5882565) (.fork (leaf 5964495) (leaf 6046425))) (.fork (leaf 50337702479) (.fork (leaf 51143107153) (leaf 51948511827))))) (.fork (.fork (.fork (leaf 6349397) (.fork (leaf 97) (leaf 738238467))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 78624276406403) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 118482109776551452888604806)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 8247209713667)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 81000834017446539126980612))) (.fork (leaf 95118293082253) (.fork (leaf 112710479093893) (leaf 17043571204103)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43433863667727) (leaf 96216999387271))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 79724190736521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 48929945346069) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1286173) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 29140078338053) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 1400875)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317))) (.fork (leaf 59927477723173) (.fork (leaf 90673421238059478307651596) (leaf 129363770408741611182047396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 106114751783085) (leaf 130572843752768134553338000))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834789) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299797))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 1564735))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 140200686117039))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 8657575997)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 12953575585) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 97926681115941660810297348) (leaf 125908377247941)))) (.fork (.fork (leaf 1630279) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007486173319) (.fork (leaf 48933703852103) (leaf 48933703852101))))) (.fork (.fork (.fork (leaf 57730333810761) (.fork (leaf 99135754527527676485877828) (leaf 99740291233316286277107722))) (.fork (leaf 130305886871749) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 135804653068499) (.fork (leaf 135804653068487) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 136903762026697) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 123710025212121))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 7181475939) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (leaf 134705544192165) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 62129454243913) (leaf 62129454227529))) (.fork (leaf 1925227) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 68727060930661) (.fork (leaf 68727060930605) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 131407143362735) (.fork (leaf 70926084202605) (leaf 62129856913489))) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 1990771)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005018599635) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 68727329300565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 140204310323415) (.fork (leaf 136905775554777) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980598971) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578824383) (leaf 70927023743041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4309251) (leaf 4292877)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4227389) (leaf 4292925))) (.fork (leaf 4260161) (.fork (leaf 4325697) (leaf 4276551)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4227409)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4309361) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4440451) (.fork (leaf 4538755) (leaf 4596271)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4505993) (leaf 4571529))) (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4473237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4522395) (.fork (leaf 4424093) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4489631) (leaf 4489633))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4424113)))))) (.fork (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4506057) (leaf 4587977))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4489679)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4522451))) (.fork (leaf 4440547) (.fork (leaf 4506083) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4456953) (leaf 4522489)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4424189) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 1990675) (leaf 1204339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1531939))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 100067101294636) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 100067638165556) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 14228611156) (leaf 15033917536))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 1794115) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 119690002524450360552145028) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 44531361898509))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 122108149311589196837830788) (leaf 10403078283)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 126945623585576176900653188))) (.fork (leaf 100617059360903) (.fork (leaf 130303739076749) (leaf 64325524299813)))))) (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702591025301) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 1499191) (leaf 132386453901670706190794902))) (.fork (leaf 66524816023605) (.fork (leaf 132990990575935767857922200) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575985) (leaf 110514274869385))) (.fork (leaf 122609439695047) (.fork (leaf 135804250415303) (leaf 122609976631447)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 119311441764553))) (.fork (leaf 139103053717661) (.fork (leaf 140202699579551) (leaf 141302345490653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 130307497681061)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 70926084202577))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 138005018599603) (leaf 66528305913909))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 69827109511223) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 17114816699)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 141304224768221)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889919) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4342097) (leaf 4292973))) (.fork (leaf 4227453) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4456841) (leaf 4424077))) (.fork (leaf 4456847) (.fork (leaf 4505999) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4424097)) (.fork (leaf 4506023) (.fork (leaf 4440491) (leaf 4555181)))) (.fork (.fork (leaf 4489649) (.fork (leaf 4440499) (leaf 4555189))) (.fork (leaf 4555191) (.fork (leaf 4424121) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4522425) (.fork (leaf 4424125) (leaf 4456905))) (.fork (leaf 4538829) (.fork (leaf 4538837) (leaf 4522455)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4473319) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424193) (leaf 1532043)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 136349106503696)))) (.fork (.fork (leaf 1532051) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 16644530296) (leaf 942147))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 136353669906516) (leaf 16644792440))) (.fork (leaf 136354475212896) (.fork (leaf 16644923512) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scPropC 12 1 (by decide)), (sz.scPropC 13 1 (by decide))⟩⟩, ⟨(sz.scIncC 14 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scIncC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 17 (by decide)), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 23 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x26e006e43d720eb806b90d5cc157005721cb9065c025ce08b800b90f9c83ce01ce43673059c019c874e41a700a73c3270127201390f1c071c818e61a380a39011c870e030e7021c041c800e43fb01fb303ec0dec82f6407b03bb3e0dd805d90cec8276007643db3076c036c86b6415b005b387360336409b208d800d987d603d640eb21b580b59e03581d5906ac81560656412b300ac0f2c839640cb034b382960096438b20c5804598216001643f320f980799f86e602e6407321d980d9902ccc3330133201990f4c074ce06981a99054c80a6072660c980499044c802607c6783c601c6436320b1803190e8cc1a300a320919008c0f0ce0e1806190d0c8286008661c180c19020c820600067c3fd01fd207e90df405f480fa61de80de902f4867a027a700f40f7483ba40dd035d305740174873a419d009d3c11d001d21f6907b403b486da60b6803690eb4835a015a70cb404b4805a43cd01cd303340d34829a404d038d3f831a011a410d200681fa907d4c0f5037520ba901d40ed4e0da805a90cd4826a006a43d530754035486aa415500553c3950195204a90454005487ca60f2807290d9482ca00ca70e940694814a43250125300940f14838a40c503453e0a2802290e14830a010a4105300140fe483f240f90379382f200f243b920dc805c986720272403921ec80ec9e06c81ac9056480b207324199302640464803243e901e9381d206d24169203481d49835201524329209480149f8792039240c921a480a490124c38901892044904240024e1f880f8903c486e202e2603881d8906c48162066278262006243d120e8806890d44c151005121c8906440244e088800890f8483c201c261b080b090184874203427c0a10121201090f040704818261a080a09010487020302702040404800243fe01fe303f80df882fc407e03be3c1be00be219f104f800f887bc60ef006f10d7882bc00bc70e780678813c411e001e30fb807b881dc436e016e3fc06e03ae20d7102b80cb8825c601701e710738819c069c705380138871c418e008e20871801c07ec41f6207b01bb1e0bb003b10ed8836c016c4336304d800d887ac41d600d6386ac02ac405621cb00cb1812c022c401621f300f31f03980d9882cc406603a620d31814c064c4126201301e31c1c600c621a3105180118c38601862043104180018f0fe807e881f4437a017a203d18774037440ba219d009d1c03a03da20ed103680d68c15a005a21cd106680268fc11a001a21f5107a803a886d460b5003510ea88354015470ca804a8805443ca01ca303280d288294404a038a3c18a008a2085100280fc883e4607901b9105c880e40764706c802c886644132003230f48074881a4435201523e02901c91064881240224401230f88078881c443620162380c4074441a22051009118044078441c2206101a11e0a1002110e08830401044102300080ff083f840fc037c382f800f843bc20de005e186780278403c21ee00ee1fc0dc035c20ae101700e708338604e008e1007087d803d8703b00db082d8406c03ac20d6181580658412c201601e61e0e6006610d3082980098438c3063002308218400c03f4383e801e8437420ba003a18768036840b4219a009a1f00d00f5083a840d4035420aa180a807284194204a008a1c01403e420f2103900d90c164006421d2106900290f0c900490804843c401c42062186880288404421c200c21c0840104200210fe007e0c0f8037820bc101e00ee0fc1b800b8219c104e000e087b060ec006c10d6082b000b070e60066081304118001830fa007a081d0436801683c06803a820d4102a00ca08250601401e4107208190069070520012087104188008830420002087e041f000f03e1b800b8101c08760036040b030cc004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c043a03068002808240402003c0383800180434020a000201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d907e082fc23b6b067d07838121c0c560b2b078d811ec0c4e0fc7024a813cc15e6042d02f886cd60ae204b2899ac182c1ffa05150301817f415e60f9f0293811741656056b076d83b84173206af075c814440a620ae707738179c0b4e0ba703338143c1fae0b770a0083fd41e7a04e30f0846d5608021f2502de848542a2a050109ca862643f3205db05ed818ac16560627031d82bcc1ea605b889cac10040b8a109502da82c8417e20f1b05cd818ac17560bc7025384ec2212b0f7b077d818ac0d560bc7079384ec22a2b04010e2c818ac0856057b0e7282c02242b056305b183bf40d5e0af3075c814440a4e0531059583b9c0c0e0ba7031683f5c1f3e045d07fa473963aca05b5077d817ec0d560bab079382d6c30b11d658932855960b360b9b035582eac0ab604a70c2c4499620ca0b2702558131c37b1106585798154c16a6040307cf81174394a0b2b07d5815ac1db618a50f6c81aba394b0f470ee884292314b1d3102004429616f60ed48f92c4114249205c50b628781416560487033e84304278a05b502a183d0c0aaa04f30313818ac16d605db095844f161ef60efb031581aac0c36059b0d0245b1608021e4502da83dec1df6062b03558176c1e0e059b033e8430417e20f6907e0817623c8b040105aa82c840cfa0bf10783818ac1e3510458200845e40b8a1c850b4283c1c0c560f1b07bd8474417e11685833e8430416aa11708e42c781416560487033e843043e620f1303158131c0c3604ab034d868123c0b051b024d8681616e20bf08902c102408160fff05c283e14088a064502a282e3c1f1e0acf0217818bc0cde04ef0777817bc17de0fef020f814241e120b0b024581724295212190adc845e62192062b07bd82d1c3e621dd1033e8121c16560bdb05bd87f240b6913b982d881ac409a515b982de87e642e721eb9831382c9c1e4e062b025581aac0af610b9826383bec2fb11739820082bcc0aa60b53020183dbc08ba12590315810ac0af60b0109ec82cac09f60f470becc16d437b31dd1076a44f661f56056b076d81664095e1ed982f083ae40a220b410298812c415ce0ee702f38169c174e06670287812dc16ee1401025681ab40b5a0f3c892cc3e6c0bd11c5987cd8189c30b30af3082cc100c0bd11f99820081404313205db07ed818ac09560f7b031383aec084e05b502798588409651899820085f240b6a04fb077d82cac0d56041b02cd83c9c15e60f5305a9843a2243304010fb483ff40a2a0603078a82bcc0c4e05270253818ac16560bab02158176c08360f3b05cd82c0416f210e987d8856a23ed304010864818ac1e360b3b023d83b1c0c4e1f310579819f4090e0b87059582eac17b605ab0f5482c04092a042d0ad4c17c41f820521056c47aa60802064102a082c540af204d28a54c158c3d1210c9031583e6c1ef60b4703138774409e61dc902f18430416260487059582f6c16f60bb50fe4c3b542f930401031083c8415b11dc98200863240cfa1e31024382cac1ed60bdb02c8810841db118c985a183ba221930b6b02ed83c1c0cfa10c105ec83b641ed20b4302c8813cc3ca21dd08924c40240c5605db0783870240cfa10c102da83b641df60b43035583c9c09e51e89877e82d8c17fa0af302578149c1d7205110595814c41e760ae7077382de40b4e0ba702d782e5c08ae04c50da0470260cfa10c107a183b622013040107bd82d1c0c4e1dd1027982bcc1dfa05b502a1819f4090e0b2b07b583ed416261e310310816422ee3052d026946dc60a320be907b183d6c0c56064688b8c3c4c38e204c68b38c169c15cd1a71831583dec0b691c71825582bec0b6918718ad88182220e305fb05d582d6c0bd11bb1829384ec6096604f28ed8c1714096515b187f383c5c1f12043d032881322356305c505b844ac6081205d9076c815240b2110b18315810aa3e630b47031383c4c26630f830279474c61fe2058105cc464c61daa05b48898c3d4c1f611e3185ec8176c17b6062b059582d1c0c4e0487078982bcc1dfa067c89e8c18441f111dd185f182e340d2519d1828c82fa223a30b2102da47b461d7a15c107f18494225a30413034682eb4099518d18315810ac16011f51820083cac0cb613518e6082c023aa3044d0e2885e441f691151831583c1a3ca3151105934594638a2145107f844946178604ca8e28c113415a114518dc881a6a30a305e902ad81aac1e4d1791857d86e46095605ea89c8c56440a4d1d918315812ea2b230b2b0303466460c1605130ee047a460956065b077446a460bce1611033382d7416ee0abc8848c2af416ba1e108b88c1a4c36230bb50988c131c09560afa8a88c12ac098d1911823b844462d020f888f08c3f741f15161183048182c15ce05e702d38199c1fce050f05bb83e241f16063d025e457861dd205fb05d582d6a3dc304c1024045b860c12060b0bd082af4097a0b5d0b3083e241fce051702d38159c1eae048f057283d2c1f15166183048182c0c7a0f4907c582b940a1e05a707ab45e863b4206088dd0c2d742743063d07c54768608ee0b7707bb8169c0cce056707f38179c09ae0f89021882d2415c91f2182bb83c3c36431401055e44c861d7a0af70307813f40be60ec307f94588608020f21059082be238430edd022e84082304314c107eb4408609ca1401059e86f060a1e05a7023b4770608960ae28ae0c3f741fc6068c88e0c3af41606068307f946b0617d2061902f4473060b520ee88a60c2e9c0ced18c18353812022183040b03318178c0cf91b41820c819622683043d07c4475061da20b8102f4465061dba04bc88a0c10f41eba0f888b20c182415920ec907c4471060816065f0285819f40bc60493076882b841ec51d818a00812f22b030bd3027e466060c560bfa88c0c1174169a0abc8b40c169c1fcd1a81833e82c04170e0bab02d546206160a0b2302f447c060a720ad88b80c185c0c621301832883e223a0305c5079282ee40af11101859c81a623c030fff022f45806163a0aef02af83d7c2803060b02e582f2c1f15) (ReplayFast.packedGroup 6 0x1f008c43c2af437820f8a8f83c3f740979170782d38143a360f0fc1058044c1e3d9a0ff08e83c12ac1ff6064c8c83c1a5408ba178a8f03c16f4177a0fbd023e82bf41d9e0409020583ffc163a0f1d034e8113c0c9e05cf059782bbc1e3e045f02af83d7c16120f0b0ec9845ea3ef706a707d38169c08ce047707878760232f70be90f80445ee295a0f9f0a3582f043f76187b026683d3a30f704910ea88502a3f7706010d1d83d3c09221d51034f810743c760b9b05d58129c15e6055307a982ebc08ba06950bc5811c409020fa702338185c2c821f208f1dc2fc40ce2158a8d1dc10040c020f5102e48559417e210db0590815c416c610950357817b40b6a045d075c81a7c3e421b2d023381584349910db820083ffc17e20ff10590815c4212a05b50dcd83ec41ea60af30593812ac1ff604c702c983c4c17c6064c8dcdc3fac0836062b059582f1c3761119b82558196c0bd1169b858e8193c0b9e0b2f057783c7c0abe0f5f034f810740d2a045d030083af43e42046707d38175c15ee0481027e81984166a0f748ff5c3bf417fa19928df5c102408160fff022782c741e3a069d05c58193c0b9e0aef022f8157c1ebe0b0902448142c1e16069f07a7852b41f3e041d0a358772c0d2a045d0cd5451ae08020b010215818ac1fd60f1b031383fc42b5711310579466ae2056055307a98100c2f1604b107f883c6c0936069b05cd818ac165604ab05d582f1c1f5605bb07dd8129c168204f3057083d143b6204a48815c100415e6118b02538110437251dcb820083bf416c60af303138149c164e04a7031582cac09560bab02158186c0b760fbb05cd82c0417e20ff1035883d14356204a48925c2f8c0d220f8d05688183433020aea8bc5c1ab4269a0f370b40859022b1705d5076e84a2a23170af302818149c16560f868945c3af40d2a045d0810814f408ee057702d38119c0b6e04f702eb815b409fa0ec305ba4682e1ffe0b4d02a68167a28170fff022f83d340d3d1ff38204864cc0b1213f38c79847cc08021eb30580447ce080204410a79815ec399912f38318859c4086d14f383158496231e704010f5982c043d720fff057982d4c1dfa19b302c681134163a064f02e782cbc15de0f1f022f8157c1ebe0f9f07a78172408ba1ab28cd9c3ed4262205928f59c10ac23a6052a8d59c1a0438b2062b02bd86f4c09e605330a99817c40b3606ab0ce9454ce0ce216328c99c2e343ba2131107da458ce0c020edd02f687c8408ce0fa707db812040a6a056c8de9c2c9c1e4e04ab0355842e233a70efb0c984474e0c560b2b07bd82dec326112d38ec982d7c0812040b07ff82c741716052f05778117c0cbe055f07af812240a160f0b0fce817240bc612bd0fc94414e0c56123c8fc9c70f435191793825386e4e17560b9b07f84764e1ffa06030cc9c614415e5119382008113439460ee5083184c4a39270bb50bc88714231270401032083e041fe21451076844c4e2a26044f0ff14544e080205010248871442ca20eeb02f582cac0956067b05938468a3fc7040b0db1813cc1f2618e307f883c6c0d36062b025583c1c098e069302978430231c70401020482cc40c8213a28db1c100408120b270253812ac175605eb05cd83b4417e20ff107c083cc42745106387fe817f415e61e5102c944e8e2d46062b023d8189c23470495021682bca2d4704010215814bc16011ca38200810243aa20fb50270813ec15f60efb0595812ac0d56056b02f583eec098e059b076881a4c0b260ff102248160417c20499026c812922b87040102048102c1ffe0f4f090282c741e3a049d034e8113c0c9e0ecf02e7814bc165e0aef058f83c7c08be065f02af82d7c1ebe0b0902448142c1e1605c909268177c167e0f3f025f82afc1d7e05bf05df83efc08fe129d0f5e86bf40cfa0f0702438161c0c560b2b035583c6c1ef60b47031382aec16f60fc7029d816d43ba204f3057983b54164213950259817c42c4216fd833c816e235fb05e30ade86ef409e60627059383c9c094e062b025581aac17560b6b030d8176c098e0efb05cd877440b6a059107a183f640b8a1a048ddec2ccc0a8613c502da456f616aa0f6908dec57840b691ebd8fce8178c387a12bd87b4871d42e7914bd82798130c0c4e062b022345cf61fe204b10c9e874f615e614750793464f60aa6042d07cf811740bda134c891ec3e6c1dd11c3d8200847741602042b031583c6c08f60627024a82bcc085a0ff088eec10040c820ff1078d8126c0d360b9b031582cac09560bab07ad810ec1e7605c702638129c17d20f13027982bcc0a320b3305dc87aa220bb0b6905b847e760802067d078382e1c0c560bab078d816ac3d1a04010280876d2253b05bd057e877b41ffa05150301817f41e2a0af303138149c094e062b059582eac1eb6056b020d83b6c17360be9077083e64168a0fb107f8477b60c02051305ef848540cfe057f05bf83dfc09fe102d05e0852b41f3e045d02f687cb4087e0fdf0f9083d9415fe0467055e83bfc1f4e05f7033b82ddc09020fa305d38199c0822053f07eb8179c17fe0bf507e8817fc161a063e8a56c2d4c15e61391031647cb608ba05ed0d96c18043e42046707d3812040822053105738179c0b4e0667028782ddc3641102d8200865340c56042b07ad815ec16020be90254873323d9b059b03558156c0bd112cd822d817a2399b05e9032d82d6c09560bab0263817ec2fb1134d8f9081ab408ce06b68ca6c3e6c168e0f1305ac83ba2349b0fa702404493636aa104d0f7a86a343f19104d878a84cd23f1b0401033e83c1c170e062b05d583c6c0b561e8d8580819041fe11a8d8200816f4201a064102a082c541fe20f1b024d82e6c0c560b2b05d5810ec21920f3b02e38129c164a1d01026982bca201b04010580810ac0c56047b03138125409e60b430b3a47bd608020501099a876d40bc60f69083a82cac0cf604950b3a8189c094e062b05d58176c17361bb48b3ac2bcc085a0ff10e3ac166c28eb06ab02ad83ba220eb0401024d82f6c376b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb87031582eac1e360f9b02d5817c41dd205b11a08c3ea41601241183308158409012811820082ec41fe21307078d814a431a127e19da083af277c304fd056983e2a67c31e91026348f865842045a9ef0cfb841dd2066902f482ca40cf929e182c18120c1fe521e182ea83eb27dc304010580814a40bd126e18569847040c952ae1820082ca40a521a809e70c10e408312ce19d208164a69c30b9502404938616220add03244a386160a0ee89870c10041f6a054102f44bd860c1e3b61025182fca76c30ebd057b8183c09fa0bf30781817ca6ac30ebd02ea83b741eea04f5025e8120c08ee04fd02d3813da74c30edd19304a98677420abc9930c1334774204bc9e30c3ed444820bb49a30c11a40cf924619bc0811da70c30ebd03058114c0ca605f29fd0caa041e792fa1855e812f40cba1e109dd0c2ddc4b42066707c88179c0c612da1876e817b4097925a1823b82ddc0b4e066702f3818c40a6206511ec049a860c020411030888e0265430609028783c3c091e05a702338159c15ce0fa7028b818c4684213009b90c10240816064505dc4ac860baa0f749990c12f4157a0bdd10604b4860c16050f02c78848272432fc105ee87dea62433fc102184848609960f8a9f10c3f9c0a2e05a702b3811dc091e322199c08182a44430f0f18c087c8258430b2b079d4d0860c0204cd0318814c41f220fe102404ff060cce05e697e0c18240c160fa70fbd8119c0bba0617078787c8463020f8892e0c3d6c0bb6197a94e0c100408560f0705808990409221f510dc882b425583067d05fe8164a458304bb055d818ac16560f9b0243899041dd130c182cd82fc241830f8902ee8c6025e830f1b08a888d024e830f2105804ed06094606a3027e4cd061fa604fc91a0c3c6c0b36062b0355810ac7283055b14a0c3ba408020ba90e60819f459020b009320c108c50813a4187da82ed40d26224182fe8110c0cf92c4187c5813f41e1e0467057b4a1060c46067c9820c3c3c1f1605770f834be0637420f889bc0c169c086e048c9dc0c184417e92b8182338175a67031091025e48e06430204809ec0c18040c1206a707f3812041fc20f8898c0c13741f152181830481a9c1f4e05a7023382b9c2e012a8185ae83e2a6503040b02318198c1e252c818794817a269030409020583ffc163a0f1d024e81a740b3a044f03278173c0a5e0b2f057782c7c1e3e045f032f8157c1ebe0b0902448142c1e1614af0eff816340b260b470263818ac09560f070593813cc15e617ff07fe866cc341517ff833e8150c2dbe140a8effc5ebc0bc60be30d6f848fc38fe067d07838121c170e062b059582eac1e360ec7031383f1c0b5604f305798100417e20ff10d9a8669a38ff0401057e856fc3c0e05010df583ff40c8217930579456fe08020f5102e485dbc1f3e1d930eef83ffc267e0b27025583fec098e064d02c944cfe08020af30201849640c56042b058081a042d35123f8b6f811341e9e19df0ec981004295a13f307cf8777e178205010d1d4677e0cfa1f9d0d3883c1a2dbf1b1102c946b7e24be0f4f08c986d7c0cfa0487059582dec1ea91b5f82008781c0a020ad50df5815ec0c82062b078d83fc224bf0f5102e485fbc223e179f025a8418a2f3f04010300852b43fe60f9f05e082c841e421565022e817c409620edd02f687dec3e4204810233811540d6e06ad02a9874f2223f0401033e83c1c090e062b059583e6c16f60ed5079083ba22fdf040108b78140416420f210b77819f420a60f068b77c5dbc39de156502f8473be1eaa057b031583fac0c4e15aa8bb7c52b420c60fff05a982bcc3a0e0b2688b7c2b540af60b7b031582cac1f360627024382bcc20b210c08bd7c3c4c168e04c70315812ac1e0e065b0593813cc15e618c9082c819f2295f1feb0ee38178c289e05c90272859041e9e0fe7020b8185c249605a705d38119c08ee0bb7059b82d34299e0edd0ae781a7c089a17108ae7c2fb40baa053d022e82f341f5a053305d4852f2299f040102a1813cc0c4e0b270253818ac09560bab02bd8131c1736069305f881134164204d48a27c10042cee0bc107b4845dc0ce20b2107e0852f40a66188f02c681a4c098e04ab057d82ed42815188f8a0783d3c1dba1d0f034f8113439251d0f85f6817540ada05b705db8169c174e0477058787602281f0f51097b81a7c2dee13f70969846f227ef06010760812040d4e05a705b383d822def15c3030a846f225ef0bed030083b740baa056d0fbd816dc090205a702b082e541dae0f7488bbc71d417e11e7787ae86a422cef04010d1b83d3c39ce1b370d8b8585c09e6062705938129c0c5604ab05d5810ac0bd60fbb05cd82c041fe2058108b38134433a20f59025246cde17e2059b05cd81aac1756055b02538632409e51a3787a88685c232e1797027982bcc0a860b4305998414c08020fff021582dac1eb6043b05fd82c0417d219d105dc82c640c321387028682fc40936069b0595812ac1f560f3b02e383fec098e13b9034982d043d52064c8bcbc189c1e4e062b035583d6c0ab61ac088cbc2fc41e360b9b031582eac16d605db0253813cc1686040d095846c5e1eb604db031582cac0c4e051b02798585e16660b708d0bc459c36e21ae708f3813cc16860b3305b882c6c095604eb07ed84e1c1fb111e78593812ac1f7604a48d73c171416e21ce782008186c0a36062b059583c6c1d8e0627029583fc4334e0af288b3c1004224e0b2502e28469c15e60b71030d8146c0c560b2b078d83b1c0a560ff10cd3c4ee4160111a782008189c0a4e04a7031582cac1756042b076d8151c17360b0107b183fc40882058108804449e304e04f30313818ac0c3605db082e83b62304f0b43059983b6416e20fdb025582c6a3b8f0401033e83c1c090e068702c382e1c0c560b2b025581aac17560f1b07cd8101c1d8e062705ed82aec1f8e0adb029d816ac09e60af30ec382c04277205e90294815042ee113878206816423b0f1db10d6084a1c0be204b302b485bf415f112878200814841f82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f9820082f041f220b010218896640a220607035782cac085212cc9bbcc10ac0b56062b05d583e6c080e0b8702f483ba41752067d028a8100c0c59217985d2819940aca0ab9075c8f1e45d72353913dc8d1e278f304df07658d20268f30601165c8182270f305591bdc82e940cca0565075c8bae26f732a391f6c49ee60c160bd102e88a6e47e120b5d1cc883e2c3da205b31db04a6e60c020ebd07608a7840ca92eb9822e8dc64557204111c9c4aae670c235391b8c810447e712cb99a9c8fce408220611024083e241ee218709f9cc18040c120fd1032883e441f12048107ae819240b8238889a9cc4704332213209c9cc180470c237190760813047e12178b08e08664274730ac5022c4a8e608ba0601030483af40a2634e902088115409823f09021882fd42f163571034181944161a0f0d11688b48415c60f8903528938273b305310f3b8b1a263b305c70269487660aa228d89f6cc18246fe22c29193083d7415ce043d088848b667d6204009e6cc1024171237589a6cc1004085206290d404a36616ee2ba90333810440bce04309bacc102c0d160fed030081824163a0ecf02e782cbc15de0f1f02af83d7c09be0ecb1a4082ae40aa23b290208818441dba2d9913f483cf4090205f5029a8cdc4091a06a1031b814dc174e0667020b81a5c1f12062502644b66657523ba09accc156c4a91259982d882c540a59299987b28500446e204309f4cc2f9c1f6e0edd1ca4811b479320673032882bc279330edd12308e0a2693305a305ba4926677e225909c4cc10746012270902338efc45e3305d713044dc660c0206091198812041f223619148c81a34087a0fdd172883e2252330601023082e8430e2061107e84d8661d7a060b028982b0c40323b60910cc11740c3a37f108c08d3a455d22ba8940cc1ac40a521306900cc152c0c253fe9830482af47c42278893f4c18240c1606a707d38169c08ce0ae7030b83e5c1e1e043110b8818441fd20f891028810f408263fa09574c18041f220651024084fdc555134e98300818241d7a0513022e818744e123f11055e8f88477120481023b82ddc1f2206a105d08169c0cce0ff702f3810c40c220f890c38810f40b4a052503468d744158606129634c1824157a1b2d023b82ddc0b4e066707f38179c0c62053105c884f4257530601023b8d6a40b4e06a10c604d6a60c12047705bb8169c0cce0fe702f3810c40c220f890312861c255530609035383e9c0b4e0467057382f5c08ee061707c4818441eba3b81021882c341e793b2983048182c0aa2043105738179c0b4e066707f3810dc0a1e058f05bb83b741e7a0f5d05ae83e241f1606250968861c258530531031883e444d41382987f68650250530609030583fb466413fc982ae84d025f9305c513f84df26085605ab031582eac1f360b8702f483ba41652346092e4c145c7c4205670247850024393060903058185c0aee164105ce83e740a7932c983008b2441d793cc9877483ea47dc134c98215816ac0c560bab07cd82d1c170e2ac102f44dd2617760fbb1da4c18ac0956042b034d8196c5be12d49827e83b0c7291254985cd8b7c272930edd10f04a52608021881147082e0408420b009b24c3c3c6f112649954489c242802050f07878169c08ce0ed71224c2bdc7411384987ba83b5c0bae05a702338143c6f131401180449e26228204bc9dc4c10dc0c6e05a705d3811dc161e32209ac4c3af415ee060f17b089f8408e6334107f94ba261d7a060b05e983b4c58812a8985668fc446012270902338175c741124899b8483fc271130ff51f8482f5c2e0e14009f84c2af430420ff49b84cb0840935270987d387dec08ce061707878e6443e412d0997048d426179a2509875e817541dba0b7507d68165447212e09834a8175416e92609834a8ac8274130601075e82bd409ea059505ca8c64409f92409876e81a3270130f0505768728a6013061702bb83c3c4b621f209bf8c133454c127f1835482fe277e3241103004afc608ce3041030548fc608ce3df1830b8f5c25be30ee902f48100417e20ff102908110416013ef18ec883c6a5de306a707d38169c08ce0477030b8d0c245e30401021583c1c72e134f1824882c0249e30f7b057d83bec0c5604ab035583c1c098e0f27033e84cc40d25337189798123246e3170705734f5c60aee343096b8c3b7408d93571832e83b4c0d593971833e82d5416013171831082c0242e3051102a8810c25ce316e107ae82af408ee067705bb83ddc0b4e0ba703338159c172e045702f38135c08b204311e7082b924f633db102c9866cc098e060308cd4f6c60bfa0bfd083883ed24b633991025e4e6c61f920b4502f488f8416f13eb1878382e1c0c560bab07cd816ac26a132b1822e83b740a793cb1820083c1c170e062b05d583e6c0c8e0b4702d583ba40bd2059302d482c0408520f629198c2d347e2235d09698c10041e0e0b87031582eac1f360f7b02d583ba4176a30e113a04e8c6169a3f111fe84c8c62182067d034982ea467c13431830481334706304bd07ee8c0c6087a305107c44ff461dba04bd023b815dc0b4e046702878183c7ba30bf3136883fca6ba311811f48811dc08ce05a703078143c17e622d107f949b461d7a060b02d983ecc77c122d1875e8182c17a60ed3027e81acc1f1528d1875e82bdc0c1e0bf307f983ecc2b01275183058fa445b420467023b8183c0b4e0bf307f98143c0b660ed307c548546169e05cd028f4b9460c16055d055e811dc0cee05a705d38143c0d1e0f8b076283b4c4dc213209828c88840c15205183048185c0cae0f890312811440c712b9187748f64468c1239187d9813f27b23040107748b2046821259182668ca827323060912888182a632304350240486464fc20ff29f48c18240c16061702bb83c3c3e4204bd032e8157472212c91857a813d417aa0fd5027e83e540901209183398ed827e2306090305813dc15ee05a70233811dc0c2e0f0f0f90812f44a230f5d17c04e44627420f889488c18a416c605029088c10041e0e) (ReplayFast.packedGroup 6 0x5e915c88987608823a1d85b883bc2543b0401076883e04170205e9022d8196c16b60b2b025582eac0a8e04c702fd81ad4081a0ed502de8710247db05051af6818ac538135ed8200819ac15d60f9b05a382b441da20ee902f482f8408420f191a6c8190c09253ced90e48d92259db060107d081184091938ed876e82d34204130ed85d2861c241db0aed1f624fdb61d7a060b028982cdc1f6e05f7030782fcc1e060ba305be8170c0cda056d05e6817741da60b2d0c434d9b61d7231c49336c134c1ee53a6d87a68a1b448da140102878169c1dae26089236cfa4470db0467178c4a1b61d7a05d514668d9244c920483023382cdc1f6e0af705e68b5227b5b38cd056583d9428020fcb028782c3c1e1e05a705d38119c1dae0ef705db83e9c166e362d02c68c4b40972044d1d964a2b609e605331792482b60c0205d516b8813c469c20f749d96ced3408120689026f82c140d3e3fc50279814cc38422f249896cb8b4169e24251da64b8b6165e27cc9b16c102c485a0b9307c983f3c1dbe0b731812814e47f89242d87678102c165e0f1f032f8142c09be33cd13e6c3d3c484a2499034f4cf3609723acd034f88bd41e0a380912668c33420c6069302c9818ac49e20f071e304eb361e0a3fc5027982bcc0a66055305668d352499b0f05187a4e33648ca244c9466c2b34709130cd857583dec1f6a224d05da4dd3617763b2507dd4ed360c020ebd02898179417ca057d07be8d2640a3d394d85888a932529b051307fc82f14084a0fc505a88184c0baa24089526c3d74158a06489126c10041da22e6505684d1360ab63cc89226ccbd40c0a0b5f079c8c8340b1a3665023383e9c1ece05d7059b83edc15ee0409128681a241e9e044d030082cbc1e3e069f1fe28cc3409be0ecb027982bcc0a660553122a811bc090a0baf1d7283e7c4c121907026082d841dba06a10e874cc360b0a27e105d78eb945c120f9e9286c2f3c1e5e049f026781134173e36c5194083b2c15be27e116844c8360816200d02318198c179e04cf024982d1c216230f49006c3b3c0802040b11fa83c7c0a160f0b157a8b7d247eb0ecb02008b7d609be068502c2811bc175e37c9140c8f3241602055b02b881aac61812af585a68d75265eb0b4d19ba48bd6085605ab031582eac1ef60b4705c38b38261eb04c70563812ac1756069b05f58edd617e23a9507f84cdd608160b2f1dca83b3c1e3e065f05af8142c1e160f4f025c8af5464ea044d034f814147169327582828a0546a6a069f12da8ced47f6a0467183ac2bdc0c1e21909fdac18240c16061702bb812f41696303099dacbd8408ce3db5830b815dc1e1e282892dacead4175e3ae507cf8fa4417a60ed302338f2d45ec13ab587e98174c796a2bf117b04f2d61d7a060b07d9816cc588138b5875e8fc446c9227e102338183c5ec20ff307d98a34409fa0f9f07e98eb94175d3535969883ed4176a36490c498119c6faa0afd028a8180c26420f9f02f484c1c08660f9b032d82ebc0c5604ab1532810ac0bd63a9505f84df560cfa22f107a18414a57ab04df076583c1469022b551aeacd92408ce0b3707db8ff14502a0af302798154c0a6634d5034f89ec41f6a0bb502a187e7269ab2f2507e68641c0962130707f88100c09363cb105958a99463b12b559b328113408ce069f07d382d5c0bae0b3707db8ff1415e604f302a9814cc48aa046f05e28bc940c0226090c838dd143dc1245583008ba941f3e05d5076e89824320e056d026088d12772b0409020583e14088a06450567815bc0bde0fef02a7812e4792a061f076583c146e9204a49d4ac10041da20ad102c086c1a792b3ee505b7811347e22364902338183c0a0a2d311df28a0541f6a0bb5108a814cc1de60673099083ebc15fa067d07a188b041df1211582f98ed840aa60b83033e8180c0a2a05e907b78116c08660b2b02d783cec16f1281587bd83bec0bf6062b035582eac085625049df2c3af41fe60bf3029988d9408e60bb3027e8ba241fa60f6f1d72816ba7dcb060902828f39408ce26649d72c2ec41fe20f1b08a88a99279cb0af703078bd844fc20ff302998154c46ca3589023982ecc0b5e2e8907b782ec44b892365875e83ebc738a0571146883ecc1ede04fd140883f4c0b5d2e6587c08c5c26ccb06091332c185c0aee38309532c3c6c0b36062b0355810ac0ab63de09232c3d44484a0b2f030083af4414a05e505f283f94082a0f0102be83df442a2051f02898f7c408ce05d702fb82dd47d3205a29752c2bcc09e60b3305a9819f41e0e062b07cd8844409f20ee89252c3ba40bd20fa902348ab82414b069f02e68dc925e4b0bcd1ca44dc965a4a2ef11df84ec960c5604ab021583c1c0cb629409692c3af45de23df102338175c166e0fb7057b8cb246ac20ec31ca48e264179932259c908efc2444b046702eb82bdc4fc232c89212c102c1e6a068b1f624c0961f960f05076f4ff160c4e0f270253818ac0d560bab02158d662478b06091e6288b145ca2191092e2c92241ef139c585f88fbc40bf131c587668144473b13ec582058162c758936c585a38ed24098d3ac58f008ab160b9204cd17a248b165f42060a9e62c18240a1e048f02d38159c08ee0517025e8ff2415792f4582828ad126e8b060103508168408092b458204816247a8923458350812027a8b064f02e783ce4163a040905c48b21415960fa507b283f2c1d9e0b2f057783c7c0abe0f5f0b008137c0a1e0b0f07878123c0b4e0ba702338159c15ce049707d38145c0c123185021e83e246902061102a88a662630b0601030489644690205510218810440c22048107c481a8409912c8582048102c1e3a069d076782cbc15de0f1f02af83d7c79b227091b248fc4408ce0ad7035b8183c5209250582cd82d6c5be129059ff48972477120477033b82ddc0b4e0ba7033382e5c1fee050f02c782c5c08ae0fd705fb8179c0c02060910bc8fb6443b204191e3c8dee41f3e3779117c81204082204c1056083b040862065107c483d7474723f090324811946a71)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2ced05b04de8e17da264902728872408ce0fa702eb891225b473a2307e18a68c0a3a31a294d1c868c63470b23026f4868e0ae60fcb1d5183d3c097232a29d51c17240b9a22429951cb88c0c0a0585034282ebc08de0423132083c1c170e062b05d582bac1e360f9b0283816ac15a23b75020083ffc1dda0bb1077883f0455c206a905744b88e7d8616411d184988e08ce21c89d11c2fb41e7235c31ed68139416ca1641020b8185c0a2e0ba702338159c176e0b37057b8123c5b8604df183a89b445ec12dc387658eb326b8705051a2182b2c1d9604df0a058b30a7d870fe7030b8145c0b4e046702b38103c15ee048f1ee84b30e76860b650b20887240a2e046702b382bdc5ec23075024789b4276873db502338175c166e0fb7057b89f846a120fff07e68a3441dda0585034282c1c175e046f03558df24689922439c908f6d477e222249a21c810c1e9e05c902e68c89474d9204394418e9b42816392116018d92408ce05d7059b83edc15ee3e8307cf82f3409da04df13f0894227d070601076e817545c1227e1026f8f80c0c56323114e082bf40d02234509454a20e09ca0b650b2083f9c0c2e051702d38119c0ace0477020782bdc091e140b18818137c4fc23dd09881c13b465620f9e9f01c2bac1f360b47056883b441dd2069314a48190c69912c03820083c1c170e3cb1031582eac15d60f9b02d582b44590234f09dfec3cd4493a0f4f02e48f5f409be0fcb11be816341e462ac505b683db43282270918048fc444b923b8907cf811dc0cee0b7702338f3140b4e0ba7033381adc0c1e0ff7058b83f5c17ee05e71c3c48df61e722d7c9ebec148c41d92d7d82b983f2c71ba0401030083c8c558a0b6d07b683e7c5d7a060502b2816140d0a0baf0237892946f920f9b0580818ac17820fa902b8811ac09760bc71f5e82d54094204cd17788b68474c20f11024082ddc1e8231209f5ec3ccc5f912ebd828288b647a7a062b07cd83dec0bd20ee905e489cf45e7a0b830234811bc7be2046710484bcf655c234d918ae49cf608020f21033481ad40c06067c9e9ec1004085604bb058082f040c020ebd0289813344ea23df117788b6841dba04670240811dc0cee0fb702fb8183c0b4e0ba7058b83f5c17ee2add057e82e8c26420ec3031a82b0c1da6045d0208811541f5a2d2107fa83cb40d4a0ba51a9c8e5342dc12add833e82e0c41223b610237814cc0ae22fc89c6ec1a041e462ac505b683db41f3e2b5d02b283b3444312b5d9d2e83c1c0c560f9b0282817a41792042902948c5760d5e0baf075c814441d9a04c517384e9760a0a239d033e82e0c47e2060107d38183c76c2048102d9813345b4223c51728811dc1ee2221902d38c3b2473b0601057e83c545902045b059583e1c1d9a3e911c908119c090228d109908154c1de629111fb681abc0d42366c924ec10040972044d079188fb40a020401028288c740c560aeb07cd87502463b042b030d815ec1e0e311d0255817ac5439311d820081a6c0cb6) (ReplayFast.packedGroup 4 0x1cc105d48ab827c670401028081ac474392633831383c9c0c5606ab021583c1c72812c3392e98d0ce6e9a06a902e283ba4094a0f9b1ce9818ac175e0f5b02ed82d1417d225c1076c83c441dc6068c92e9c9b4c08dd39d3822d8156c165606ab020d8171c0b362b929369caa4c0ab22f411ba9810ac0c560feb07cd83b1c31020ee90e608ae4c17522ae105d74dd4e0802294107cd8116c0cb6062b0595812ac0c36043b02b58106c0b8e05eb1b908ae4c175e0fb9182983bc4096206b1035682c040aa604911cd882f8409a13053875e819c416e2056d05e083b0c09d2294c95c9c11e453260ef10338815b425160533057e899b253270601025883ec40d5a0681031982d840d42128a9549c10041e0e0487031582cac1e360f9b028d862041dd222d902d4898725e2733e3026f83b2c1e0a321302ba8f6b41e7204e50b20887241fce046702d382cdc1f6e0477076e814f47f8a045d14564c84e17da3dad079c813944392046707d38175c166e0fb7130483e7c179a3fc51752882b408dd33e387e5814744fc23dad131182bda4bc737a3137182db46dc604df02768bd8c1f3d36e387e588b8a4dc728e3026f83f2c0a3a22e39e768119c0bae0b3707db82bdc5a1128e385f688d8c1e9e3d6317b1c11740d2a05d51c7682dd457023cec91b1c172464493d6387a883b740baa296305918f6b252c704e50b20887241fce041702338169c174e0f6702eb82cdc1f6e0477031b82dd4179a053d05ca8b5c41dea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32731d368139470da21c89939c10040c020675023a88d8c1e9e045d076e8e3b40a7a3ced023b8119c0b4e0fa707b38165c0aae0b57035b83edc09ce043707fb898cc58662f411a19811bc090a0baf1c9983e6c08b6065b031582cac0956042b030d810ec0ad605eb1f198dc8416020bc102488120409a204c105f081ab40aa639b09c99c62041dd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf1f022f8197c0abe0b5f07af82c240912050b07858eff40d3e2da302c68978c1f862f1305b683ce462e604df07e589f8415ee046710e48d99262e70ecb0782813b41f3e) (ReplayFast.packedGroup 0 0xa5e0ecf02048102c1ffe0b1d05c58113c0c9e05cf059782bbc163e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 45 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 45 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 45 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b45 : f 45 = true) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 32, 41, 47, 65, 76, 86, 91, 99, 113, 152, 168, 193, 205, 207, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 45 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 91 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h32, h41, h47, h65, h76, h86, h91, h99, h113, h152, h168, h193, h205, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b23 b32 b38 b43 b45 b49 b56 b76 b84 b96 b102 b103 b107


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4dc).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 48) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 48)) (b48 : f 48 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [97] := by
    by_contra hno
    have : (neg 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 97).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b48


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4b838ba0c5d022e042ec00b83f3a0f9d03ce0dcee0b9c039d0ece836701676199c099d00ce87a703a77820e000e40d3a1a9c0a9d80a7072741fb20c9c049dc1138013a1f1d078e038ec363817b20b1c031df0e8e0eec837641a380a3b02ec0cec8647413b03db3824703b64023a06d81e1d838706b6415b00c3bc3438143a021d0e0e060ec0838103a001d0ff60e6ce0fec07ed0df682fb00fb61dec0ded02f60cf6fc09b013da01ed0f760776c0dd835da0aed01760e76e00d80ced0276823b003b61f6c0f6d0fac81db06db782db00db43ada0d6c056d865b025b402da1e6c0e6dc0cd836b21a6d05ac0536c04d838da0c6c046df0436003687eb41f5806b303d60dd682eb43ab0075b876b036b40b5a19ac09ad806b07ab41d580d5bc3558155a02ad0e560cacc1958095a08ad00560f96e0f2c072d0d9682cb00cb61d2c0d2d029604acfe192c092d0096878b079660e2c062d072c868b028b701160e16830b40858105b00160fe683f340f98379bc1798079a1dcd06e602e6c3398139a01cd0f660766e06cc1acd056680b3029661ccc025906660266f8233003343e9a0f4c074d86d302d34069a1d4c0d4dc0a98329a094d00a60f26c38b01c9a064c1a4de0c580a4d022c80930216600581f990e2683e60313703cc02268213437301733002601cc876607e37e0f8c0d9903c6816606666099801990f4c83a601a670d4c054c80a64393019330dc6024c82e300e3782260763401321f180d8d816303c640e32198c098dc3630163203190e8c00c6c3d181d1a0d180519f03460d4682a340518391b06460246824641118011b87c303c340e1a1b0c0b0d80c3074343c301a1bc0a181c32061904860086c3c181c1a060d0d06050ce0a0c1c1901068703030660c0c04190206040cff000c0ff483fa41018001b0ffa07fa81fa40fe837d382fa06fd417ea1de80de980fd077d40bd20df419e9e09e801e90f74817d03ba606e819f504fa807d07bd7077a037a86bd435d015d301740e74833a023a7c01d03ed20f6903b4057ac36d016d203690eb406b4e0568196904b4805a079a60e680669017a0e7af0d340534809a438d019eb027a0634823d408d001eb821a001a43f520fa807a987dd06ea417500753f0ed407ba836a40ee80b530dba0cd482dd403503d5383aa01aa4355202a81ca9832a012a406ea08a81d75e0d7400a9079481ca06ca60b2803290e94815d065d704ba00ba879d41ce80ceb0d3a053a834a014a7c32501252012907140314c345014520229013a0e14e0c2804290414800a07f261c740fc903e405e4f01e40ee48372418e80b930ce404e4807243d901d9381b206b2408ea0ac8087580b2001d43f683993f8332013241f6a08c800c981ed06ed4176a03b41db5c3e901b6a05b50cda04dac1e90036a1eb5075a035af0d5a055a80ad439680e93065a025a822d401683e6b83cd01cd4366a0b3403358752074d40a901a6be0534094900a487920392606481935049a804d078d7071a0d248292404900893031a0424801207e2783e201e2437120b881a35828d00e24046a0d881c35c3310131201890f440744c0d1035120c340435f820d000d43faa0a88028983f501f5437aa1c880bd5c1910091203d504440044c3ba83e120f080709e1b080dd502ea867502c2609d403090e848342007570f6a0284824241da80dab00840d6a82b507827c1c100c1202d50e6a0d04c19a8141204d50104046ae00d41f5507aa870203026075408090ff807f8f03f80df880fc436a83be305aa06f8817c406a83aab8355067c413e201f01ef183bc01bc435e015e3fe02f01cf106788155013c6195408f104aa803c07dc707b803b886dc416e006e30eb806b8815c402a832e3c12e03caa0e55032a0d2ac14a804aa01710e2a062ae0e700455042a819c001561f940f9503ca0dcaf82e500e543b2a1a700a71809c0365438e20c700471c10e000e205950fd807d8c3328132a01941e95e07b01bb105d880ec076c60db00e95034a86a502a5702d8014a866c4136003630f58075881ac07257e0c940495044a802507c560f141ab10558802c01c570f98079886c540e603663058a059880cc43a601a63c0a60326209310098018ac3c601c6206310e8a068ae05140a31048a8045078560e1406150d0a050af8085010c4106200301fd183f4070540fa21bd00c15c17a007a204150ee8040ac1ba00ba219d009d1e1ed00ed10368800507f961ad00fe5056880b401f97066802688234437c817cb006801f2877903797f0fa802f283d4433c80ea30da805a880d441aa00aa386540254402a21e5009e5807907b941dca06501a51e06e40a51012887140314604501ae505728214001470dc8017280e443b2039cb06c802c8866402647c032019ca1e9107480348c3520152202910e480648e04e408e5024880390224600901f110fb207b2f0788038881d9436c836230588018882d943a201a2381440244406ca1d640d658159004443c201c23f0cb20308868441420042304b200b2879941cc80ccb87040699418220a64041180990719410200023c18c808ca086500320fd2c3fc01f4a07a50dd205d2e03a40fe103f086f802f8603e01de106f002f0f8278007843b4a0da405a5866907b841dc209a401a5c3d480dc20ea503520d52c15c005c21ce00ce1e0aa402a50e5283290129608a400a50f9283c901c9702700470803843648164b01920e92834903d87f814901d8436c20b60192580d807584124a0d600561c32c012c201250f1200b0c1c480c4a1e6107300330f0d3005308098438c0344b0512011287094184808c3821801094104a0060002587f107e841f401f8be1ba00ba101d0876801f160da005a10de2866802f1701e204d0806843d403b8b0750035083710171786a806714154209c401c580a801284114200a01f21c1e400e421ec507620362c3588158a02c41cc5f833102c8406421d200d21814806484124204c408c5c01883e8a0f4503a20da2c1688068a1d440121e1e200d4507108151018861a20194505108251005170f220722808840c88348b05220122870807117c1888088a084500220fc2c1f080f0a1b8505c201c2e1d840c2106c28108016161984098500c20f42f0742034286a141508050b0e42064281f041780090b82210021407821dc00dc18170067043e081e0bf827001c1403821ec01b0583b002c140d821ac00305c3a0815820d0502820160c1208020a1e050e600660f02600460838140c08340b00600502808143808180b8101020143e820f40000581d006d0416800683e1d400d410ffc8150065060ff807f904a080500390703200d208290437f004830e2005fc831000fe78110077e4108200400df987e003e040bf207801b81c1700070219f904fc06c0c03f03df20ef806f9f86be02be40b0202f81cf9833e013e411f219800981c03003d020e81007c0fbcc0d0035020a800281e0f780c8102408220002061f000f01038081de06c070dbc05bc80de4160006030e800680814002407c02003c020e0103000d00c140004021d7906bc02bce1978097900bc8700079e60e7806790d3c053cf013c0e3c831e4180008f3043c003c87ee41f700f7386ee02ee407721db80db9816e066e408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7b057d826ec10f617fb0b4b87b9c1a9209b30fce87d7256d3177519b4c29643e361f8b06d54b5a6161217d306f9880a413652969840082c243e82081105eb87be43e160c3116e487eec19f5226984008337411aa0ad5068e823745e120e0c9834c2c242fa632a9046e87d74123a31a906a485fec140e09bb053d8309c172e095514d4c5fcc136531a9858485f4c3f3a1ea904d9825542d2e09bb06134caa64c520b089154c25545b921fbb07134d2a63f7616e69254ca4a4161138a9858485f4c3df20a550477833bc3dde2dc90fdd8201c2dce099719e4835243eba2529848e8e4a63f3a09b29494c33ec100e16e70618835242d521f5c9314c339c3dce09e704dd821ec14f617fb057d8349c1a920c310554825524053169705cb826ec14f61f7b050388724186133c98b738265c7b932c01046e4b72619ba17e7064b87ef453931ed305818374a439316a906a44fb2616120cfb04038980418613ac986c287b1c1b8e09bb0fdd82e1c148e24c98bac828e271930801066e8237419ce0ae70b73826ec17761fbb06f38359c192e0dd30f6982c0c3f7a08d50b6a838b2629316ad10a4c339c7c9309bb0bb34b9263d3a0c1d1ad8499261a120de105f085b4264930dd104e88278414220b910fc8831443f5a3d090734825a4165e0daf0bd7821bc18de1e6f041e87abc75123709064582cec5d121edb04c587aac18b12e8985e98d6045b420a629d44c330c1c9a0c1d1b848322c183608b506ba87a743daa35b10586825745e1330610b534dc2615560c589384c2f4c2e660b3b06458236c13853d0986848bd445f2224d11e688c68412620d3105988335c1a1e0d8f0fc782d3c3e9e0ccf0567838043e12094f1fb8883c47fe225f106ba4ffc62cfa1fd50f8887fac10361ec3064585a2c167616db1ac08ae024be308b507018388c65e20adb0645859ac16761f110f6187b6454a132f19ac08318c57422251070a85cec3db2168b0f3585ee241e31e9d12b84fdc618960a4b064585a2c14b60b3b0b5585b6c6b02356096b8c256c13161f3a92b8c33742fa616a30726830746b62095d067382b9c2dce09bb05dd87eec1b4e0de7068b85a9c192e21b106ba85cd4116a0b8d05fe87ef41546093504f982c343efa16fd05694d6c61caa2c0106ae8a6c62d2e31b184dd8339a4363095d0673826ec2ff60da706f388b0479620c6d19984f2c619ba358105318218c1416082315c082e3416760bb5064587ef43fd6087d0fea4ccc619ba0adb0b6d87b6c1916168b04c58316c3fb60b3b0b5d8206c3f960a9d0fea82b7410fa1ff10fde83714176a099314184e0c63ce61fc29418c33742fa60e4d1f408339c13760da706f385a5c3f7a3ed118e8826cc1b662b81060585b943de531d185ce85c8c17193ed185e985f4c10460d2305c685ccc173a0db304d94f34617a6088b18688868249a30bd305158e28461a30c8b04a18350c56012f5184e787b742fba295106c08222c15160c8b0b4587fac14361fd514f04a54617822ca106ba838ac430208b49b28c33743efa16fd06e94a946570232518b7285ee244a3358106318ae841c2a173b045d85a2c17161e6b0fd589a025f230c1b050d8322c2d160adb072d85cec7b2335811fd04b6461a7a08b510c08396a7323081504d44a64668020d0898c8c342417a6174b0fa58232c15960c8b0b458262c3f16088b051582eac2cd60c1b044d8326c18b60a5b059d85cac18d6085b066d87aac1bb6358112b08d584127a093304e787b742fba1fd310f08362478220a15070a8318c44231eb9052c4f04663c20d8107088bf841baa0d750b4e822d41bea298097f0ccf8477c20ba504e14ef862fda09b10b644cf8614c60863068a82c8c53c21fc10bf685b2253c308b506ba4c7863f22326090f0c34242e120ae504288ab84180229609570c360461c20b2304318318c10f20b151c70c356419b20e589870c22d41aea0bc104108396418b20b15048a8298c18c609c3045c8c8026ac32e411fd04958619020a771fd04a5861a120bd306c482b9410a239a106c08fe84126632619c308298c3e320c5905dc833641ab13861858a8a1863e320a589830c2eec15cd20618f5d85b027f430bd315d08350c6b423d810b994ae8617a6086306318250c5b430a0b0b994d68617a60d4312904e68612d20d6905dc4c68659423b8090d0c2f4c11161e8b0bc58322c13161f8b056d87cec16b633209650c3424468224a199a08362271430bd30515824ac1a560c8b04c587e2c15b6095b065d8cc866b02173305058f60418c625218711834f27243091b068d82c6c3e360c8b0b458262c3f16088b05158296c16760cdb046587b6c1b5635811ea0828041c02090111a08cd04768234c110e08298c18c61e7d14e04b7061a120cdf06c4497062eb20d389ce0c5e741a9129c1862c826e413a121c1858a837441b820e589b60c7a743eb926c18fae823745583179d068e8352245830b0905d487ea41a9134c186848362417a616df0619834f41c46086306e88244413853b4186848c90417a5334184288274246830e1106e84f50648823e410b408333c139e2b81069e8282c68813e4195208b9061cd20969062c4990658021f5c9d20c2c4c3f792a4191208ee0264830d3306c4489061a120de105f087b4268830e230631491061a120bd30b6e87b741bba3d8115c08ee04131217329dc0ce6041b012b81868482f4c3d1217329ec0c282c15860a629ac0c302c1a460c629cc0c7e4413a129818591831443e1921818b458286a7d030c1d0726823726d03168b0b6d49a061ab217b89d40c26ec2ff52a81869e8360416b61f8b0bc54b206132e2c011240c33ec100e16e71840c38c414620b090fae823742d521fc906a44ac0615b608629980c36943d8a17149e80c5de417712d0185e987de4420239018b998a4062dca0d23063c484063d8617a5061c4b806100e0a311300c7d441a913a0186a4825442d8132018fbc85f6244030d090b9f8d002580330010be94d0061b020d890f458262c12553001868585c2c1365) (ReplayFast.packedGroup 6 0xb5319bac348c3f6617329ebac23c41b112d75840082c2444ea09bb0fbd838c414620c910fa882d441a9216c104038c9d63f7617ba913acaed416113c7585ba82c6c3e36098b0fc587b6c1b562075910887e8a7f6b2c0104aa4bed63e361f8b06d583962776b0d9306a94aed62ff6170706a485e743ea209a89adac3474185125b5871483942736b1f6505784a6d61496172b063585b243fb20b109b5ac342415ca0c1506c4823242ce522b5868487ee42f720b290728492d61c462f35061d8322c2cd608990fdc4bcd617a60d5305a98280c15261fb90b35879ac1916168b18aa85cec46f1293585e98222c3d160c8b04c5830ec62aa1f3b1dbc4a8d61916088a991aca7e414112235941a85ff41aa60d3b0fc5830ac1c112835977c83822606b0bd30445828ac167616bb126a8bbe412123b79068482f4c14760e3b049d85a2c13160b8b040d82fac2e36340506c4824a41a521715063985ccc15261ef29a6ac24a42e2924d5868487ff42ffa0d53051d824ec1a76168b05c587e2c1036171b061582dd412121fc11a028e5561b0229558fb88362262ab0adb061d87e8c2ffa0d529b2ac2f4c48aa1fa30bfe8308c1aa63c558b99830ec68ab0c8b059d4915617a60adb0f6d8322c13160b3b071d85ccc15260d529dcac342417a6094306a182d0c2f6e0ccf0b6e87e8c15b616db0f6d8322c2d16098b0445828ac2cd6081b0fe582c6c1c1209091a0283624125230958714821e2412b1fa30631859f47771371585e98222c3d160c8b04c582b6c18761f3b0fd18354c19e61732948ac2f4c44720c8b059d85ccc1c121fcb06158262c3f161edb069d87e8c19e60d52920ac342417a60d3d052d8256c16b60c8b04c587e2c179609eb0ff58246c17b60c3b049585e2c16a60e0904848d0141b1209290fb885c541b021fb3068287ec414253ce584ea8b396116a0b749a72c7dec11f609bb05dd82e1c188e24c89fb2c5b941a462b649bb2c9ce417a5276584f18378c18e12b65843c859ac3cd60c8b0b4582b6c18760e5b0fd182d4c14fa0d3c9f32c2f4c14fa0ae3153285cca74cb169106a44a9962dca0d230fd1821e415b634658645859aa48cb0b230fc68318a50cb0d09070482424494a0c8b060d8296c16760d3d1f52828ec1c76093b0b458262c17160abb05f585c6c4a893ea585e982d4c14fa097d057185ccc1a461fa30f6d8262c163627b89252c342417a60aeb04f58246c15b60bdb061d889e416a61709057287dc42e2a0d81068287ecc3f621fc104328284c3eea0b750b6187e34116a1fa3050d8348c2d16173b0b994d0961c1e16f70bfb87fdc181e17570bbb82bdc3dee080f0507835dc53f23585195c87a74558935c585e9828ac12560d2b06458262c3f160adb061d8256c19762f389562c34241c1209090bb887ac44c8a0c3b051d838ec12760c8b0b458262c17160a2b060d8296c16760abb05f585c6c1a7a254590bc836243ee20d810fe087dd416ea1f8d045a499161aa60b5306498338c708a0c8b052d834f413c633f89c22c246c44f21f7106c087ec43f820bf705ba830742cda17350b9682eb47c9209669ac2c2b741c4624f90f4e8382412121eb11e428222c3d160c8b04c5830ec3e7620049e42c34244e0a0c8b0ff58246c1876340506a98362418061f7110fc49c161a120bab0b3582cec400a0a3b071d824ec2d16098b05c58206c17d61edb0b8d87e8c680a0d890572838a42e2a3c05843c8b0162db20d589a02c26c417620d810fea82e8416e9200585e98354c16a60a93067185ccc2dc633f985fb830742cda35b10b968257460c20d6694fccf5e41c462ef890fcc36043f820b74977cc2f4c17961fcb06158322c13161f8b059d87b6c1a762778927cc2f4c14560d2b064587e2c15b60c3b065d89de63f463b7986a982d4c1526237985d985cca7af30bcb1aac830ac46721f8b053e834ec16a52179868482f4c3e9208c90b8a85b942e660ae31e74489e6179609eb0ff58246c18760b5319dc8262c1c36095b069e825f44f731f751ddcc2dd43f1a2fd899dcc342417a6092b0f9d8362412121f4904d882ec42e2a0d810b7282e842e660b75057187f5265730bd3044587a2c2f160c8b04c587e2c15b60c3b0f9d82d6c5e730b53069e89ce614fa0ae3159cc7e8c66730d230b9948ce617a60bcb0fe5830ac1916098b0fc58296c16761edb069d834f43f460b53069182b8c2e65223985e5838227873098b04ad4b0e619ba31d10b918f96270730c8b04c58296c16761edb1ec84bf66174208b49becc33743dfa2dd89decc21341c121f7511ecc20ac1716171a96ecc27f43ee535d9865182e34155a1ff294ecc322c11160d8090ecc7e2c15953ed985e182864127136d985da87ab24db31e8b0f558ab6650c20d80996cc2ec41b1122d984268b96474b21f749a6cc262c1c7524d984268fd6271b317d3048e82dcc161920d98fc18fd66714221a118d089d662e960acb064587e2c14b60b3b06ed8f6426ab30d3d12acc322c14b539598fd18a5667e320e3a98accb9646cb209089f2cc2a0c3fe52e598426827426cb32a590fe549966171609aa9d2cc2c6c54b3098b04654c96619160c3a912cc322c11d53c598be985a8c706134598be187dca48b3098b1c2cc7aac14b12859857d8b3a410f6091d17ccc7b9c11b93799846e824747bd13b99866e82c0c1a061ff291ccc5f4c2ff60a0704dd829ec184e0ce705cb8255411ba1f5d048e8a6a24d330b090f548c6a412aa091d06938237414f609e6924cc7b6c13160b1a944cc396414c620998f558fc6613161eda978cc2c2452d22d190bc4889a47a321fbb16e44f4661a3a33c8968cc2c242fa638a91f0c87c94114a095f11544f866161224a90fdd8325c5b921ed306778c1a41aca2ce916b4830c43eba1f51180cc339c40333a8106a44ffa61a9217fb0503826ec14f60ce705cb87d747bd30b9d04d94b7a6161217d304038389c2dce099719e4835243eba1ea90fce8255455d3177304d94cba63f760e2704aa4f3a6158616729674c2c242fa6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b071d8322c13160a5b059d85a6c3db63fa10b9982b0c48c536e3868482f4c12fa167d1c7682d4c18760a3b071d8322c2d16098b059d87b2c10b60abb046582fac2d361edb10bc87e8c16460d230b998d98c1b020de105f082b44189a09d512de4d98e16021f7116414e98e3d7617bb04dd87eec19ce099713204d18e1ab23d009231c7e8c16460c4c9431c342417a63d79070482424136217c11641838a411e231a3053e82b0c65060b531fb28f152534734550b994c68e61460ae31c118354c79460d230fd18aa8e3db632a384c588a8e3d560e589e51c2f4c2e660d930b9d8e28e2d16083a9451cb10c464530a385a98df0c1a7617c1161e4dc8e736a17149391c5cb4479a09671991cea04458123239561837dc1c1e1f770b7b827dc2fee1ff7060782bdc7af232b90704824241b0217710fd882fdc2eda0cb50f4e8cf0a70470c3b071d8322c13160b3b0f6d8dd926f870b530bbe828ec2d16175a99e1c3374106a0c1d1ad88257419ce16e704dd87eec2ece0de70f9382eb43f7a0b03057a4ab0e1a120bd31da1824941a4a171504f582fac1916098b044587f2c3d560d811fa68242276870d091ebc8cae41c12090906c08270413622c83071482b442e9608cb05658322c13161f8b059d838ec1bb6376505a94b10e1a120de105f085f8413121757056885d2c11960c8b04c582cec1c763e6505a948e0e1c9a0a4d0bdf4b60e43b20dda9ac1c22dc159a0db69cc1c342468063e8304c48ddf27d07248313418f00c1b0126838be08f20c18363fcc9941c29f42d8623f49e41c322c72992c8386848d7141b11248386848820c15123d7904844820e5e9a0bd305a982b8c14fa320304268242417961fcb06458262c16761edb0fd18348c2e660d0905e9824941a4a172506448aff264071f751101c926414c53c0384458c5f4151534038fc68919449321f749401c7aec2f7609bb0fdd8381c7d921e710532830a257fb088b04a5859ac18361fdb06c08c3f41aa60b53053e835f469fa28fd050485f2c2d16084b0525831ac18421fd90b884d3f6177217b905918394251fb084506c94c3f61c76093b04c582e2c7a99377d86848cae46b8a3d79143282f842fc20a010580822247eca367d04844c5f61916168b048d8286c59c9367d913e8322c2d960c3b13b282d4a44fb0bd3060d82cec7cca173305a982b0c14760e3b049d85a2c13160b8b0f658216c15761edb0b8d8919479ca25bd863887fb41b4a167298dec2f4c1a4635a116b885cca6d7b166b052d8d68410f12abd8645894b2657b0bd31b6e825a41ad20d2f0597836bc2f5e086f0637825bc120217010434890f4787a0b53048482f2c2f961fcb064585a2c1316094b0b3582cec10361edb0fea891942dc63339115a488f619160ada9e1ec34ec587b1f8b061582422487b0d090f588b9b419160a2b0b358c77414760d3b0b4587e2c10360c2b0fea8382417620d890572838a4734131dd85a98338c1b9a2d2d0f574db7617a62add05998ee5255bb315d0fe08b9b41916088b0b358296c1b0235a1069e87a646aba2835174e8c0d416a61fa306e685b6c3faa168b040d4d5761a120bd3069285c942f71315d868482f4c473a0925069282c942e4a0c890544830cc1c66330d14a68322c1556091b056d830ec48ca0d531c468388c1346392d16c885dd2473b241507118fa725b3b0d090b40834c416621e8906678273c64693e9d977c824225d3b0c3b071d8322c13160a2b181a87b6c49aa1fa2964ec2134535a0b551c768bc72513b1fc105e0824246cb20dd0978ec3424623a3c1d05f085f84131217b7053b899247eda08cb07118d3645e69311d860087e445cb231590fa58232c2d16098b040d838ec4cd93c1d85e98fbb41aa60b5306b18a7b412120bcb0fe58322c13160a5b059d87b6c18c60a631ac08350c6b420bb3069785cca53db0d09069887f0442d93eed8684838ec1a76098b0fc58232c18560dd107048242417820b3110b64e3b612fa167d05a98a56414c53f6d86848320417c217e104c485edc4c923f650ba582b2c19161f8b052d82cec1bb6256090b6ca9b419162e6d8ff5830ec4cdb1fd506e682d4a54db0d090445828ac1b020d2f1dd682d4c1b9a1fd5040d85a2c3e96334106e885d241b113bad8684828ec1c76168b04c58206c11961fd519a08cb62535b0d09116c87dd417c20d1b058d85c6c2d16098b05c58292c11960beb0f6d820ac1ba20c630531824242e9209c10f8882f641b7217149596c354c12060c3b064587d6a5a5b0c1d0b3688f324a5b0aab052c4e4b6180221cc9496c200467921fbb0bdd85b0419220e310fbd82bec1376087b0b4b87b9c7b91342d841582e2c13560e589416c28c41c621f511d324ff361cb21eab06d58262c3f161edb0f8d8d532479b33c90b968b7363f760b669ae6c7f04121125cd841582e2c13560a5898e6c322c155521cd869e8296c1cb60c8b0b4582f2c3fd60c3b041d87f541aa60b5306e682824519b0cf106c94c33619160bca9066c2bc41c113f4d8be0839625e9b0c3b071d824ec1916098b05c58306c7a9b1edb0b8d8d53616ea2465045a4e53615560e5894a6cbe3412fa09d505be82f5416a60c3b051d834ec1916168b0fc58222c2cd61ecb0fb5830ac1b02170506388aa325f1b330d064582f2c2ed61feb05ed830ec62aa0b53069e8396c16b6168b0fc5879ac2f163c8d06c087f541b9a2a8d850485a841b420bb89e46c7f0410420dd505828284a711b2b0d069e8ad941cb6168b06a5879ac1ca23b0d8f5085ee2561b0a03052c4cc361296166b052d834f46b4208790bdc87a6414060e5106a98a56448c9360d8b728348c3f4609db1906c2e2c2fd617149e06c2f4c17561fab064582e2c15b608bb159c480362db20d5904e182eac191608da9dfac2f4c3f6617a511fac2d4c1ab20c3b064582eaa4beb1691068e830a4161a0d07043d8269a5deb17d30bfd8281c13760a7b0bcb82e5c580209b3048e87dca49eb35b506a44e3d617a60a2b06958322c3f160adb061d832ec3f46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0112a38250c1a860a330fd182b6c3db60c8b04c587f6c3f960e3b07048a3341aa52547869e8a7e414b60e5b07048322c2d160da1067885a8418761e6b041d8a40477692c479fbd82d543daa35871f55825a41ad21ed7058782cbc1b5e17af0437831bc12de3cdb176d8821a6b0f0d0905e98320417c217e10bdb822241a7a29f91fb28296c12b6090906458262c2d960c3b0f9d82d4c2e660dcd10754821e1a120bd31f55839a412d20d690587836bc2f5e086f04b78f36c2e12383b0b728b01c740e0b5305d985ccc68aa2a329d03c28ec787a168b05d88206c3fa92c07944c82f4c2f1a35fb1e1e8242416a60bcb0be58322c2d160b3b040d85ccc2dc617b314dd85f526bf70d090f5882ec411921eaf177d8338c69f52efb85e982d4c18760a3b064585a2c16760abb167dc59cc2e6534fb860e89c8c2eda0aaf04268caf468493f7b86848f7ac14d20e6904b4835a415ae1ed7058782cbc115e0daf0bd7821bc18de096f1e6d85c2416922edb1c1d85d942dca1f6507178f20c17a609cb059d85ccc4f760b53069d87e2c185620cc93ddc2f4c19c60bb30b7187b8c3d5e0c2f04128c6ec7377342d04844a6ee109a29b498ddc34243d621749155187e8c5576342d07044aaee2ee230ba995dc7b1c138e09bb05dd85fec2d2e0a2711608fed261770db91d9d8814c155e176d06a68af4a767708010bc688a8c131608cb053582b443fb217770fe7821a43df20c65060e8b5d43d22227514018eb24137609210fbd85b0416a20c309c1dc5c5413d60beb06458262c1296166b0fe5838ec69fa090905a988f4c593a1eb105d88338c2f1a0aaf0f5785db457a52edb868482f4c182a1f490fd28242440b60bca9e6dc342466b60b53061d834ec19161f8b0515859ac18560d89070482b941c520bb899adc342417a60ce3112d8242417961fcb06458262c1456166b059d82fac1b120ae50bdc8cdd42e29225b85e987ac44fd63a1b0b52830541a0a279b102dc322c2cd60b3b199c85ee24f370d0905e985d2c17960aeb056d8382410ca2a9b0b9985cec1976168b0fc5879ac1a560bb91d4dc38a41b112a9b868482c242fa608f3069187e8c2f720cc305ec879ac2d162ef5071588b041b120a2907148352415a20d1d0bbb85a4418520e070583826ec14f61697052b8b0044c371f7304d94e86e17a6381b0b9985b941a4617150bdc8d19413d5381b868482cec19760c8b0fc5827ac1a563d4a93f5c2f4c2dc61fb30f718bd2c18e13deb868482f4c78a63f6b054082f842fc217b70444834f453f23f65052d8256c12120c8b04c585b2c18761f3b05a985ccc2dc620eb8f71831c27ed70d0905e98faac2eaa3cab05ba8246c1a360b1b0b8d87c6c1916168b04c582e2c3f160a2b0fed85bac2fb60beb0f6d820ac12760dab0704824241aa60b531ed58362415ca08f10b8a8364c3f660d0506918219445161fa29ed5c342417a60bb106d887d241426171505d98f1d27d570bd306c08222c65720c8b04a18350c15b61fa29e55c342417a61f550b9b8213c1cbe0d3f0b9f822fc197e1ebf061f89dcc70160ce31b658bf2c54660c8b059d85ccc2dca242b0b8a87d24134a0ba5048485f2c1056168b05c5832ac13560c19072c490ae1bd60beb0b458262c2fb61fcb11194bf2e17a60bb30fd285b8c1c7e176d1de98b72a7b970ad106264b72e12121fcb04158262c17160beb0f6d826ac40ea17149b65c342417a6354b0b7187ecc3dc62f4b06388242417961fcb06458262c14560beb1ea54bd2e1a1216cb0f658322c2d160a2b06f58f52e1b120ae50b8a4d52e1a120bd3112585ccc16760cbb064587e2c17960c3b06958382447660d529125c34242dca0d2314c58242417961fcb06458262c14560bab0b3582fac2d361edb06c485c543f462c05043c8214414a20c4c94c5cf22c19160aab0575827ac15b617150fd18341410ca228b84ec8396279170d09051582eac2cd60d891e858d8343f4629150f6d838a4131608790f558356411b20e589e85c34246c16171505f58262c3f961eab0704838a471c208789b05c3424580a087907148214414a20e090fe58262c2d360c4c9c05c342417a60b53061d828ec1c760d3b1e1e8322c2d16098b0fc58272c14560bab0b3582cec3d960b9b05f587b6c18560e091fb98362415ca0e290b8a8e3cc2e660d231e0287e8a71e70bd3053983694179a0c709fb9c34242e121f491b9149dce17a6327305a9830ec1c76093b06458262c17160b3b05f587b6c13560a6306318d6042e660c731539c88442e293273868482f4c19c6343315998b6cc19160bcb056d830ec1c12358106a985ccc19761f8b069588ece1b1208f11e514b6ce1a120bd30515859ac16760d890b9982b941a4635810b6d87b6c13b6168b04c582e2c2dd61fcb0f5585fac1c1209090b8a838a41a0a0879072c8236410c92b33868482f4c54660c8b059d85ccc2dca35810f6d8276c13160b8b0fe585fac12121f490b8a4a8ce17960bdb1119c242417620db105094d0ce17a616e305d9838fc14c6176d0f6d8262c3f9609091de9c7ac457a70835060e89c8a47a70bd311698c74c14c6358105d98a68c72a531d3868487b6c1bb6098b0fc587f2c159609090ba48374245a70d091fa98d60415b60ddb064587e2c14560acb12504fd4e1a120bd31ca98322c14560b3b06c485ccc15ca33410fd98c8341995395385e985d2c13d60adb04e88374414c60c6306dc82ecc2e2a0bd913844f14e2f1a319310298a14c60a6173e9429cf3441b01305386a6830fa40a70bd30fba8c80c12360b1b0b8d8250c1916098b05c582cec3db6093b1ac088de416a531938540836dc7eda174d0bab4da4e15ba16dd0f6e827741bba087d16ce8f5e465720e0904848db8c5e26398311c18a84a5e270d0906788d98c3e923e1305a9830ec14760e3b064585a2c13160b3b055d82fac42f13e138571829f47046360d1e518354a54270d0906c08e60c51460be10bf08222419a23f6515f18378c13c63e65063882cec191616ca95f1c2f4c16a6) (ReplayFast.packedGroup 6 0xa3f068e85bd44eee33c896efc877c152e087b045385bd441b20a3e90efcfd642fa616830fc18274c1ba60a3f0fc98344c15ea09b311ab85c9a49bf0b83069e4e37e7cbe1f93068e8dd7a41bf1f0305624fd7e3ee20e0897afced3c14c5375f866e8cf2411ba1fbb067385f9c192e09bb0f698274c1cae17130fde8267477313e5f8be98a67c7f3e33c9046e8ba7c3f760ce7057385c4c192e09bb05dd8d9442d2e1f97130d4fe7e19ba17d3058e826cc2d2e099704dd87eec3d8e1f170bf387ef42e263a1e94cfc3374167a0d1d174f4fa7e3f760996974fc5f4c679208dd0fdd8339c5b9209bb068985a5c1365349f840085f4c6cde23ef068e8cf2411ba1fbb067385eec5b9209bb0b608344c2d2e09b30538822441852090705dd82b9c173a175c970fc7e4c1365361f8b3582cec72013a1f840082c2419ba17d3058e85f241b0a0e19057e85b042da617bb0fc987eec132e09b293f7c200419ba1769067485a1247df0801066e85c4c69de09bb0f5d882dc2d820a71070c83614138e0bc705dd821ec112e1e7b06e9833f4194134ef8584833743d8e0ce70f8b823741ba617c9057e836124edf08010584833742ed21f6906748294c3e8a17c70413826ec3f761ec719e485f242d09366f8400833742fa60d55046a8335415aa17bd059b87e3c115e0a5f04af87cfc157e16bf04df836fc18821f3d055e87c2c649e0b79064a826543df20cef0be28bcbc147e0ced0b7a85c9c3e4e09bb0fdd85fec2d2e16e719e487d74615e28af858e8f7a2615f0b090be98fcbe4a520d489797c2c2418ea1f831ea78ed3c645e17ad0fd68d1dc127e1f131c648294c1c3a1ed306a487c5c13e20d9d04dd85d9c1759322f9217824fc3e261f6d060e8e322485f0bd30be982734669e2f4f051487d442f3a1e8d06d382e9c3f4e09bb05dd821ec3ef616fb054387b1c19ce1e9705ab820c41ae209190fae85d7414220d8506f6824743ea609b3047987fcc2e6608230bd28da3a5e9f0b0906a4835b468ed3b4f85e98302c5b41334f8b48835b444d13d4f859d87cec1916098b055589b643dd20e5890a7c26ec1b4e1e8c9727c8d5c1365364f8f6982d1413093a4f85848ffa42fa5324f96fb8f03c609e09e514278e4dc1ada2b769427c35b462ed304f858485f4c7a1e0d490bfd87fec140e09bb05dd829ec184e0ce705d382c5c172e3f0f0732826cc173a0d6d0fae4da3e1a120bd3167b85ccc3d861fa3056d87b6c1916098b051587f2c1b120bb104844fc3e2d46095505f282a8c761f1e9d0b464ac3e3eea23d9048448c3e1716082a9e87c299476ee17d30fbd823ec15f609bb05dd821ec2d2e16a704938255417ca09b3058e8ddda781f0b090b51828c43ef60afb04dd821ec2ff60da7068b8249c1a920a6504aa8279417ca0aa304c64b7de16120de50fa8828c43ef609bb0b838369c2d2e26b7065487a3275ef0d490ba8828c265ef16a30b538245c716d2cf7868482cec19760c8b0fc582cac1a560d8905d885b226eef1691070649dde3f761f269dbbc5a441c612b7786138249c1a4e09bb043d829ec2ff60afb04f38c20262ef17d30bfd8281c13760a7b06138339c172e09550fae8399458ef099d04d94d1de2d4617fb0503826ec14f60ce7060b87c5c172e1f5d046e8290c7b6d33b792fa889d2476f37990fae4f6de2fa60dd304e9825cc736f0df304d94a6de1916098b059d87b6c2e661ec3053149ade2fa60a3104d482bec3f3a087b04d98249c1cca09549c5bc7f0c141928b7853d8205a616f2e370b60482de10020b090f5d85fec4e6f16c1044883522566f080106dd8271c2d821721059085a124a6f0b1d04d94e4de1612175104f28352414ca0954971bc2c243d7617bb04dd87eec3ef62e00911bc247413653c3785e9859ac14b60d3d1ad082d0c761a0878901bc2f4c12860d430fd14df5e2fd20e5893ebc262c3d553bd7855a87ef257af0bcb04844cf5e10020d211eebc5b043d7609bb04bd8338273af25cd07044a75e1a3a285898ebc380c456921d784c58fb5e17d61714976bc20042d2e099704dd87eec3ef617bb07188b35e192216c09a6bc2374536209b29c6bc7d7451af0d9d06a44c35e173a1f5c906bc2c242fa60de505f289d5e1a9209b305038cd5e14f60b9691abc26ec2d2d3d5794ab824042e020ddd041e8b11a52af0bd31d4b8d65c7f2e2c9706a182d0c2dba0bdd0fd18a29c15b61edb06458262c3f960e090484826c47b8d3f97868482f842fc217b7050082c046d262c4707118e5645e693597868482f4c12862c9705f085f8414020b011b49892d4588d3a9785aa834043e0209dd0fee8f7aa592f29f9070482424582e09b11b498a29c1c46293506c083684174216a1159682a4c642e29170645859ac5c2e1fb8948bc2f4c18760b5305d98a8ca5c2f0bd305d582cec1ab22a178f6185cca642f1fa30f6d8f05e131626d8960bc2f4c7f4e20e714f38e06c6c1a173310e382b8c4fd609c10be089f1c17560a5b06ac8d68418721fa31cf3cda0418d529e786848efd471ea36551b8a8f0341b12366306ac823c41b0208d90fe08c68c637a0d3d0fd1888f414b520e785e98ca0c4ace0c730b6c8b01417560c8b0575830ec10ca0d0505a94959e1a120bd31c0d88e9c19160a2b05d5859ac14b616bb06c4835641a7a35a10572838a41a521ec3063c85ccc14061ef29fd3c8c9c534e381b11d38322c7b8e0ac3185348e9e17a609eb061d85c5416a616e511bc4a69e17a60c7318538322c17b60c3b05a98341414fa0a1318de87ec4514e2935179a8e29e2d420d809453cd31c7d5530a7868482f4c14560b3b1ee3836242e660add07148fd92464f0d091c138e3d41b121f710714823c454ca322706458222c7b8e0d81056e87f0450c5322785e9830ec62aa0d5305a987ecc7945382785e98e06c6c1a173310e382b8c7b8e27c78645827ac62aa171505728b20a7b8f0d090515859ac14b60d891ad082b94612921c785a9830ec14760e3b064585a2c13160a2b055d82fac6d6a17149a63c2f4c2e02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b0fc58296c16761eab06ed8ed3ce5216a9184269d684116d7291973f83964437e0c63052c879f410060d3ca648c34242d021e81069882cc41a1e0ccf070087fc4179617cb0fe5820ac1916168b04c582e2c14b60b3b06558232c17d61edb04d58ed3cda227511173f8396414c61e7d060c5b446109a75a105275d44617a60dd13ad08293c737e0a6305ec87b0c2e2a0ce50b99584462e4e1f270453826ec3f76087b06f385a5c2dce0a971dff5e846b7c20a690734825a416d2086f3ff0834243f320aab0f558322c13160a2b047582cec11960beb23f08ed3c1ba20d89066487d942e297fe184269d684155d6fe18b35823ac3fb617b93eb0829128fc308f1047283112b7c31f653f705af863f060d74a5f0c2134187d73e18515824ac1916098b05558256c5cfe0e58a6f0c7b0c3fb175e186c08a644f002088aa2f0caaf4111579e184e087fc2b3c30801058487aec2ff616c106a487b0488417ee185e985c64bac254e135708322c2cd65ce106a182d0c2f716ae18ba582aac1ba21f99052c8370418fa6ce0ae70c23ac8ec16ce1845582aac18321f98aa70c2134b1c268e1065799e82b1c30a6f20b05a38682824761064582aac14b20da3173f8396c12b6168b04c5879ac2f562680a3b0c2eac2cd60d6b0fed835641bf217b905228388cfac30d230b4957586d7420caf05379918482821ee90fcc82aac3d560c8b04c5828ac3e560d6b3f3050586eb421fbebf30c2cec17d60df91da785c541a120bd305d285e941b1217330478821441c8a0af30b94509862e960ccb064582e2c167617eb1da785c52c8c35d4124a05118611161e8b0bc58322c13161f8b055582b6c3e760b5b072c8ed3c9f430d3d0f3e8298aaf430d43043159e86eb420c3ea3d0c7ba41222373f072c5ae8617a67ea104a18350ceb421fbf0fc18213414b2209904315d68610020b09067696684f14216c0acd0c337418f658c1053d8310c108608170fde5fa8610020b093e5085b042f761fbb040398a841a917aa1868482964a4820aab04788322cad8162a1868e835b467917ca1858487b0492820b550baa95c84187e0ced3c50d24041a3a0d490bfd8201c140e09bb0fdd829ec19ce1f170bf382e5c77fd57218fc18213466d20d74bd90c200416126e2104aa8caec184e0a270493826ec1776087b0f5d85fec198e0907057d83524c24216c10ffc829c4566e35b4b090c2c243eee27ef05e4838c2dc430b793c1053886197209e90fec558861a12422106918d8343f460ba5056d83624191608f138205088617a617330bd285c5413d60c8b06b587f6cd301442185a48a642f0435f410be28200416125f812010824bca3814021868495a04b58249c10687832bc14de0d6f0fbb87be4105e1f650b8c925043dd21f99055587aac1916098b051582cece0820beb1da7823c42e2a0ba506c45270610020b0928e0c5b042f761fbb04038265ced820d48a760dcd04c98176c186b699b02ad830a2b06c459b062fa63a6314578cf22b5830801058485f4c2e5e16c10bdd87eec100e099706a4835b474c67f8119e45930617a60d6305b182912b1831ebb0bdd8e98c13761fbb0f8b8265c7b6e33c8afa0c200410827d40a7a0c2f4c3eca171929a08358c16c60c7f052287e0ce6832abd047554d06810249410fc187efafa830d6d28a05750619320a9906c08222c2f160c8b0fc582aac16b62e7f304052506e3022e7f2f805450692020d1d1cff5050611d60ceb064585a2c15560e5b173f82962cc830cf10478836045322640104455290611160c8b111c5490614b231cd3820509061a123d4f37c089b64e8023b4f06c08262c12560beb0b8a83824174a2954b820c35ac11d60df90622501061a927f8184ce894dabf0373812a405be0617a6088b0f458322c131609eb056d87cec769e3cfea5c0c5fc41c89738186848320415020be10bf085edc14ee0837173f8396c2d1617190fb2879ac1771698186fc85a4c14897181872d8356c16b6168b05c587e2c19d60b6b0bc591c02ad030d090734825a41ad20b690b8087e6415560c8b0fb28252c2cd608eb05dc8d3f41c520c44aa40c342417c217e1041b85c643eca0a591e809420668ca0aaab040c93fc1cb140818b8c87d94be030a5905558322c11160d6b047591c061b020df9067883112d6036d01173f8296c16b60c8b0fc582f2c2f164500b680dd00414b20aab06458222c8a030e09067883602b2030d81064c8296292030b0919e4823743f760ce7057382b1c13760bbb0ffc85fec120e2b3706a4829c418516a0185848cbfc1a9217fb0503826ec14f60ce70f8b82e5ce001740185e58956476fd6401864582ec457ad7801864583444467d6801868883622900317a106c05c0061ada6000a800c8c3c135560018be987d74133a09b3068989ffe14a61ed29dffc337419da08dd0fae8f6dc5bff0843062187ef24bff17130fde4e7fe123a3a4e94ffc200419ba17d30bb487da419d21e850fa28344c5c3d32ff86b68cafa45ff09bb07034f3fe2e2a1fa30bd28cce249ff09e9069e4e3fe11163c3706c04c3fe1456092b06458262c15561e8b1abf4edfe1796082b064582e2c111609ab1abfc296411322861069e8df5c1b01217f862987ef27cff16c3069e4b9fe130624de9b3fc2f4c14b6095b06458262c15b61f3b1ac08a85c5d11247f8f748360270ff1fb106ea8ac3a60ff0bcb12ac8e6fa7f7f081d06164befe3eea17750631859f43ffa0d3c99dfc934479a2086316c18c6826b7f3f59165f8e6fe1b061e83069e4c6fe2f220d8890dfc5d2c15960c8b0fc582cec1bb62f5e955fc344c3ee532bf8726898fa457f091b1e5fc322c14552cbf852d8256c16b60c8b04c587e2c2e96092b0bc58c6826e7f1eab152c83742767f16ab0b45831aa667f3455055548cfe2e960dd09e9fc33742fa61f9306298e4fe13661fbd04cb884fe3f7617e69f1fc7b342d592e3f84138d8fe14a61f44931fc9dbc10020cdd1a4f8e37c1aaa08d5066a82cdc3f1e08af052f82afc137e09f7067c8b77c109a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb0bfd85b9c679249c98fae8347451ad51c9a2388e6ec2f960b7d06be9ea22dd931fbb2764c5f9c192e4f48ab64c2c242fa60de70bf3826ec3f760ce704038265c67921f5d3e64c34747e5d5cc99c9483522d99309e90b6185df2e9930c9906c055326100259a12264c5d84e19178c9844583604d1931fb12464dd004121170c98fb085b02a193087104848e6ec17960de914ec5bd262d320d3ca7a4c33749692650906e987bd413ea0a8304fe87ef296932dff066e5cd263eca1719210458d2619ba17d3062987e4cda931fbd0709826caea9324590f6d5552619ba0e530ff98320c1759594985e982d542eaa0c5f045f830fc12ea6809048d82c6c2e360c8b04c582e2c16761edb049d92cc2d4930c8b04c582aac3d16095b3fc450926667e0a58be24c39a412d20b690617981c4160a6449b69885aaa88930a9939045e1263e0a176b0fb58322c2d16088b052d85aacff137989052c85a641cb20be9069e55e26119a0e30b3c4c27f48f130cfd06e95ee26196a16acadc4c2f4c2e6631bd35585ce2613220c28a9c4c2d343fed63898f5a87ef28713176b0fb58322c2d16088b0b559e622ab13170305d6596261b124589847283912f3130d8106f483962d3130d0905e983624164a0c5f0b6f87fbce5120b04b744c384c6ca21f72bb44c337418a609d30f8183312f513168b05cd820b2d51329c9066e52a262e9a0df6b944c2fa41bd22a80b144c214c10ea0dacbe44c5f4c2fe60bf305c6532261c260c4306e9552262e0616acb244c26146c9e1ff8bc44c29e42eb1588997df8298ad1130a350b60522261b2270898f8e830a2a1130cb50f7a582262fa617fb0503826ec14f60ce705cb87d7411ba0b9d15745ec2612e61ed2ad84c31943d096b098fba820841cb17309866e87aec18f609bb053d87c5c102e2dff04e95d426159a2c80aa84c2334aa616509864b94424108609d2ac84c34f42d2638a3072d5c42669521f5ca884c33742fce0c970fde8274c11fa1ed2a704c5ad42d81760985e9821cc17661fcca304c30942d1e0a99052c940041411720986a282854128962098f4e9b02284130dc506225f026143a1f72ae04d0dc411b96c098ba690dc43eb97409844587a2c1916098b056d87cecffe16809848d82c6c1916098b059d87b6cffe33b4f063157fc62e9a43713ab853fc611962340bbf8c2f4c12460a230b998f6041a795bf1854c834f2d7e3214f067352fc6133a2236b9f8c33742fa617630fb187b4afbe31ed30fdd8325adbe30d6d26f8c294c1b5975f1858485f4c3ef60afb04dd821ec2ff616970493966c41a9161f18f5d85fec74017ef1866e87c0c2f316ef18b4b82e5c13760a7b0fbd8339c140e3080ad78c342417c217e1043c5cbc62dd209c2a978c20d4183a0a0ca178c339c11b97cf18b5285c52b9e30b6539d85b3c619f63b7721985d3c617a660f10b9982cec3e760c8b04c5830ec12b6623106a9583c617a60c230679834f4ece20d52a7b8c37a41b01777185d583564ed61677185e9859ac16761733069185b9410f17371846e87d74143a3de8a1b8c7b9ccae2087b05a882bec146175718f4e859b43eb96571867387b9c1376087b057d828c41c621f51105b585c61bce09bb060b5f9c610020c910b488c2da9ce3361f05e95d9c664b20a5aab38c2c242d2e099705cb826ec3f760a7b0fbd85eec140e0a31329889802b8e334d506845b1c618562ef90fc585ff41a760d52a238c34241a620b3106045a1c6196a16f4a438c7d7411ba507186ce90102c0e308f9042c501c62fa61697072b9b2c2df634bd106ce8e98aef630d891faf83602cf630c8b0b4598ec43ed609a506d882c12e7630b1d0fb954ec619861fa2b1d8c3424145608eb23f083622db6317d307138265cab63473104aa596c6158e08270bfc87d12b36309b3040a8255293630b0911cc835242fca269924185fac6a0621f5caf58d1ac410016eb1859485bccfc6176b185e9859ac16764d30a358c28c41c620d51166b5aac61676223d06315cac614c639e70fec58ac614620e31040082d4459ad6cb18ff9826ca996317fb0503826ec14f60ce705cb962c6476e17d2b458c2f4caba20859055585aac1916168b0b3582cec18d675310b9985e949bc1473186b2826caf6630997129b8cf22d663082904aa52cc614c60b5306a9833cc46f143318584833ec100e3af6b698c5a2c3ed54d318b999d4c61a463250aa98c7a441c616531840085d3414620e3105a8822442d81713186c8834e2a2630bd30b8a927442f717e31868482f4c3d861733059d832ec19161f8b0435834ac1b120d1105d285f62a4630b1b0fba588c62ffa0d3ca118c2b6c3db60ddb06458262c3f16088b058d82b2c1b0258318bba8268413a148318fae82554a06309e7053d8349a8063091b058d8322c13160b3b0f6d8ba22afa30d0905159674410a20d88ade8c5ccc1a460878a5e8c2c242fa617bb1d3187eec133a080704cb8cf244a6e0d48aae8c5ddc3df21fcea2e8c5d5c3df20dd6ace8c2eac2cd63462a4e8c348c3f4a1732a8e8c35dc3df21f0ea0e8d050418897ed184a99a804f6420cf905e9995441c7a093d06b182d8c1a660a7704e7835bc3f3e0dc5266882134eb420c7ea668de3443eca1719326088964d5c178d1bad0831fcd1a31f8323d09f5441ba209d106889cd4419160aab052c832641b0275e10545823c411ca168b067583912e6a30d090445828ac86a331bf06c05f5462e9608cb06458262c11161eab2c8059546b4a2168f05cf838bc106e089f054f824bc8ca220d93d285f94611160a5b06c08b9fc3f2226d9152c827428ca3084d3d28dd6842d3d5a51868482f4c1b8a7591069282c942e4a0a3704c7834bc2e5e0c5f0b6f96144109a75a106af56146ff22171935708322c2cd66fe1071185ee2ff234b9106e882444ba82414106229d68419e20d5f06c087e0c8bc14b918ba58232c1916098b052d87aac5cfe47a12ea082962eb230d0926489e84419020a8106f082f842dae17b7354887b448323174b046582b2c1916) (ReplayFast.packedGroup 6 0x67b10b555fde63d7617bb04dd87eec19ce0807310c59de611160a5b30bc5ede619f27fa8adbcc8d5c3ef56b798b739886296f31e9d0f565cde6161217d30f928229412a97d79870482424daf30d0906d885ec472a95579850e8244c2e594579b4bc83822f2f3179304ce85ab2d2f30d09048482ec470fe3954b0bcc34f43e6a0d80bf3cdb1e42d195e79866e85f4c3ec608e30bbf87a741ada31493ab8569e6161217d30f92822942dee09550f4e835b42e9a7eb0b63ccc6c41b4d4c79840082c24196216b105bb8353c10d2174d0fb687a743e16757110a487ab2ff73091b058d9a0241916098b052d82cec3db677f0bddcd1364feb26119069e52ee61a120881064082a043dc20be10bf08262411ae16d7071b82cdc3d6e0db70fdb859dc14020b01047c97ae2c373099d0ff29fae62f261ff2af5cc5f14ed716eb98b61827a4e56176b9ab9c8202c769e0b3b0f9d8322c1316174b05558246c12b62649052c839642eae0ae90434912e411320d3ca25cc27a416fa0be906eb917442fae0c650512833343d225c390bd6833b43eea08b6ab9cdcf64116e5639132485d5c10d23583349c9c4648ba2096d0f8593f6414c61edb04c587aac1cb20be90beb82894dc716939b11c87c2cf8720a5906769b8e4184a1719041b5b8e6a9926111376489202ac73174b046582b2c1916098b0fc58296c3d560ddb3948588e68ba2367f350c5f0e6bf320aaaae1ccc1a41a3a08dd067382b9c3dce09e704dd82eec10f60a7b05c38311c15f60d27051c830c4f1120954a7ecc2b0c3cfa0e5905558322ccee17bd9857d8a16410f60d1d17cc5cf6681b20add043e9c4641bae44d90bd695b642cfa1e7d072c82aac3d560dab06458262c3f160c1b052d82cec3db61f1b0631835d4efe208b4ab6cc298c437e1edb13248262c2eae1eab04348396417d20ccd0f4885f5c144a1f0b178c87eb43e260ab6a26cdc36414c632030f6d82df4654570d98b3e879f45f6a1f74a06cd0164b6b17f59a7ac87ff410062b68a7acc318cd0121edb0bba8262c1c063858adacd5564e6b27f9906315cd663ffa0803052c85aac1b56168b0fc58206c3e365b98aaacc34f414b6095b06ad8322c13160b8b05e5822ac1556176b0ff58246c15b61f3b05b5829641cb20a6306319c96418316a59846e9296697521f5cb92cc2f4c90b217750fba931642e66092316c85316617a60c7305d987f5410e21f05040485e1417f148598fd687f541aea170d16c8501669f327f99856d97e6619160a5b350c53e6614c60c630f618c6f2cf334a413320971c415e15b99aacc85dd2d73316e90f5283964c8921704b1ccc29641cb20c99123f576663f5a175f21e487eecc6515599a04c835d2cb330c25051285fbaf3330cdd0fd682dfc879255e9052998666d5121f033f4cc7c4ccb615e99869e9fc6414c60c630f6190a62cd330a5b05ad8322c3f160aab0bc58ab62e5331f1906c054a66183a1e9d04ae50a661a120bd3069e8308c10060a59055587aac1916098b059d82fac2e660925069285c52c1335b19350c502663f5a1fd4bf8cc2b6c3db60c8b04c58222c3d560a59072c85a6448fd5b19852d82d6c19161f8b05558236c15b6178b052c8396414c61f1906c087ba413854519872695b24c03159198f558df5c4db14919b50c9c4662d8609e9144c5846614b60b5b064587e2c1556091b0bc582964cc331775358492002f4330e4d2d0cd5b24e8316a199ad0834f418c608993aa4588661612174d3e0cc7d74173a179d2db483522e8331e9d0fae8339c2dce09bb0fdd85a5c192e701984e994066d7d20dd2b00ccfa04c6520ce70fdd826ec192e169704e998fa41ba547e98fdd85b9c132e58b0b5f4c33742fa6179304299b522c7d30cdd0be982c4c12266de98fde82e4c136575e984898d162abd30cdd0bf38325c13a60dd304298e90293d317d331949d5c43f760ce7064b826ec13a60dd30b4b95ba62f26091304d951ba615b61edb06458262c95d30a5b0f559fe22a5d309f70566828fa85d33c39173f5f3a6161217d305b2820a469ad74e9847c9c9a2a9d30c2f0f57821c4110978e98bd883602b1d317d3070e8237419ce0ae704dd82eec2d2e1f9704d982d9412265769b7448b722ced31e9d05da85ab2f6d34be10f7b56da6f66217d2b5b4c2aac3d5609ab06458262c17160d6b047582fac105654690b8a87fc4140a0df8bcb4c28ac1256696986458262c15561e8b30b4c256c8cd14169863d8a2dc3f795e69b23485f94db614e6985638371c3ff21e84b334c5f941a914669852c9a9a4b7e15a69842987ef2d4d30a591beb9d322e4d33581111e9b1a2c4d30ad906ac509a62e9a5670be34c39a412d20858b634c25a41ad276b0ba34c393499615469867283912c8d30b090be98201c2dce099706a4894dc16b950698582835f43e0940699b3f94742ff53080929d49bea617961fcb04158322c13160b8b052d87b6c2e365888a5d4c2c24f99217d2a9d4c2c54fb9163a9a2948253cc1527ca9319487eec8d5269a9069e8296c19160bcb05045a6a6144a0c8f05f48d0b4141161a986da85b028353087d16e48338c3e260c8f05f482214c8920e58a354c28241796082b064582e2c14b609ab069e9a2a41cb17ca98fca88b0488e2080705e587eec191639bb052d834f4d153087d05f48323c3e262dc8b054c2ff4b6521f951160911c4100e0bcb0fdd8322ca21208eb289456ca68c120a0905e58322cf2515329a5a48374ac6530b090be98201c2dce099719e487d74143a0e1d2e64514a6a3927e28bc94c2c242fa608eb2894948a4a211512986498294c8892168ebf14df7241412742905e59b1c46ab1562984fa87bd43d6a09b50fde838d42d814a298be993b24a4531fbb040385b9c132e33c9283887d72985330cd059d5d0a614120bcb0be587f2c10560c8b0b458262c17160a5b059d82e6c10b60cdb0bed87b6c13560d3d1da7829641cb208030fd19d824103a1fcd39788204a87930a5328845f726769e0b3b1866911c29b930b090b9387c9c1376))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3107188254474c9515585ac835242fca1678bf2ac7e34df527fb91ae687dd2ecab080106739a954137608611030569561b860a0cb52ac2c2419ce1ee704dd821ec2ff60afb061885a441a9217e5113a55156b02a6b94b22ac2c243d7617bb04dd87eec3ef60aa706738201c1a921691068e8dddc18620c8d0bae55e56d1926b94b3cac7ec412120bcb06459e322d72b589530ca82f2c2f96082b064585a2c1716088b052d832ac1356171b06c08396414b27f890bd08306413aa0b74b0cac342412120e09043882ec4fa2a78c906c08a64419160d8b049485b2c11560aab0575827ac1b360b8b0b8a8396413360865060c85b3417c609d51c79562561a12651504848382417627d153c648360453220c8b0bc5824a4155609eb056d87e2c2e2a0e5905ad827642f4a09e9214c87e8afa2b0d0906d087dc414b20d891e5f82aaaca2b0bcb04158322c1716088b052d826ac1b020e59052c827a4de915e1584008342416120d6d2b529d41499620ae70f7385b041776087b064883884120e0afb061887d441a920b49068e8362418520ae53e78560561a120bd3060087ec41baa09091a0182f2c2f961fcb04158322c2d16098b05c58252c14560bab0b358306c3d360a5b059d8212c14960c6b0b7582e6c10b617db05f587b6c2e360b753e728356485ca0d3d2d72836242e220ae5061085c541afa08190432829cc18595ae5868485c241ca2677105f682f8c185942e58ffe8c75af9cb0d0905e9822d42d9a70e50ffe820b42f9a0e510fd182ecc2e12081cb872c342417a608b50b6682b743ffa0e03041685f343f460bb3040e8204c15921fe9168052d96161217d30468830c43ef60afb04dd821ec2ff60da70b4b8395c3dce1e9d0bae9a5961a3a091d06a4826cc2fca35d9113a5f99617a6094306a182d0c2dba0bdd0419823e4d34a0e0b070a90e943f1a4264a932c20e41b821fd8a132c3424e0ca38ff136c8322c13160bcb055582d2c12d60e091430896d410f170658684830043f620dd5286482424179617cb064585a2c129636bd05cd8216c2fb60e51040985c247f7d63a5853087ab2874b4f2504315f69610020b9105a8821e42d82096b0f608f05a8b4b0e31051882d44fce169a5868487e8c15b61edb06458262c11160a2b0fe599a929d4b09bb067395a961ada36c0b352c2424be4a0e08bd52c2c242fa60d6d243852a961a1278a505a9830ec1a763c3d064587e2c3f620bb10445828ac185677b0bc52c34242dc609e33a7889054526a3e9d127c888d4be4b1fb105d88e5529e4b0adb0f6d8322c1316088b051587f2c8af16b25b5e28371a964b0b590b3c5cc961c3a39c0a992c222c2f160c8b0fc582aac16b60e59052c82fa4b7e165258503932c414f60b9716005a4963d4a16e906425c4963eca1719289895f42824b0b090be98201c2dce22c1057685bb412b966258400827d43dea0a3527045a89610025629066e5c89614b20c993cc4588961116178b064587e2c15560adb05ad93e841cb1642586458262c11161fcb0f5590be2904b6eb9304c5c09615fa0918a812c9d64f70960259b3f8f53c769e4918afe2c28c412c216c0a7e2c28d4d0e177c585dd87d9ccf8b1e9d3dc451f161b821ea106c056f16128657a0b5e2c7eecc7894bc58b738265c580258b0b1e2c265ccd8943c58400833743dea09f50b5a82ad4186a41690b6051716f90a7505160085a5c132e09bb0fdd85c9c2fce6204bf62c5bd42e4e1f2704dd87eec2d2e66c596009cfe28d8b1ebb0bdd826ec3f760ce7040389b02a58b2ac10fae58b161b4e0ba704dd82eec19ce1e972c585d316138a0bc5061b87f5c8fd258c5866e85f9c192e650925a48314c4bfe0dd2bfa2c5fec100e0a0704dd87eec14f61f170bf399424172e4b49280c52d168fd25284b9a2c7eec3e4e0a6704739a412fa8b0af506bc830d411461fbcbaa2d0644f709554584a38351c13760bbb067387fec3d2e6a58b8a2c342417a60c63053187b6417b20dd9375885c52ec8b5c451da782cec3e760cbb06458262c3f16174b0f45834ac1ba2578504e857116ac720dd104e8911145cfe71192f4c5111612b60b5b04c587e2c1256178b2bc25411616761f3b06458262c15561e8b04ad8b9fcff11578586848344412224350bdc2c27441a1233410fc89b6145cfe30ff142988d041b115d85b9f083622db0b0d0904ad82d6c13161f8b049585e2c1b12234106c0526161c5279e0b8c2c296c12b60b5b06458262c3f160bcb049585e2cfaf15685866e85f4c162609131c9f56a16161208070b739272411b952858f9393b22c50b0b093088928a2f90b1f4d2b649cfe4ea0a1fbb0f9398812c90b4d050484512162fa60dd304e98244c736d4885858485f4c133a0d9d04d98352412265cf0b782c34241bd2563939f08274446823a9abd82c3074106a0e2cb582c5f4c1616090b04d954c16161a5d05055388d5c58015d05846e8bc2416194d05b69885f2aea0b17bb1d3187eec100e099725d48cf22d20b4a052482c7b34e20b6605066e5441696926204b082d78141c7e4b4925025781619ba09cd0f6692d24cc0956058710835c2cc0b0cb50f4e82bd42d5a0c352d3452816106a7205865a82bd2a40b083534385881610020cdd04fa87bd4186a0a3530d487ef2a80b1fbb06bd91016100216e105c082b82d00b56c930025201615720db904dc944c2c00b4b493d0c500161aea0b1b0f8d9a02413161f8b0465836ac13a217c525fc56fe613a21fc525fcc26e414b173f9840385b9c132e4a5919e45f7e62d2e0b9704dd829ec19ce0a071c6b597e62e9a5c08a2fcd8444e5f179f98fc18880cd7c169f9a2648200293f31fbb2af45c7e63f7651f98b738c35c9df141f98fdd85f9cbdf34b493a0c5bbe62f2609b2a77cd6da45bd176f9868482894184a0c1f054f824241c120db11eba5cbe69d921fbb317cc201cd6f142f9852c933e41cb15cf986f49d322d9f30acd371c533e61c12090906d085f041b0144f9912c82f2af1f30a250612830bc1c5e08f9062c983e61556) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1d26ba832441a425d04bd76c2004e1da0b6f042082504c78a65253dea87eec3dce0d7b043d82bec19c244acb276c2f4c2d860c391b06835f459f548ed84b2828e2e1db0cdd0be99e2b4aeda17630fb185cf4197a447533ea55db6c78a7bd50fdd8339c14ce08e704dd9bd34c6d9536d860e941b2c6db080124b687b34e80226d9334c8262c61fe1e9d05f583824bc2a177131d2525b6139a7401136c8262c919217ab04b582fac3e760e090bb8949b41b027d150b5082d24ce9a1765113a549b61a12088b05458322c2d1616cb05558372c14b20e59143085c6411320af1394485c2418e1506d840082c2419ba16a3366a832441a6a0e212e82830c41c1a27232abc85bf43ea20c8d054698fa480e21fc306a487c5491114dad87188a75cbaa955ad84008337419aa0ad50b5f836fc1ada71ada1c682c24ca4a62c506a487d442f3a1e8ca756c2c342dfa3c58ab56c25c41a6a172ca356c339c3dce09bb043d82bec919972ad8684834c4166217310f9882b3c1b9e1f0931d45d2b611a246ccaa56c89d42d220c28a256ca0b4161178ad8584997e48b4a6c09068e87dec2f3a2018a056c7ba413d22a80af96c7a942dd20e591d9f85f62ae5b080105848339c3dce09bb043d85fec1b4e0afb0618832442d22654d06a48298410c2179d05c6889d41046176506f296bc4106e166b0b8c8aaf2825b0b09046891b34e45a09bb0bfd8369c2d2e0e57396685d742f3a3a6525b25c8b610020b090fbd82a9c2f2e0c31064885a443d22654d053083184df9a1e9706cb82e5c1776087b053d8351c3f0e0a0728aa5bf3616120cdd0be99c7342eba0b9d0bce826cc1a921ffb04038301c17761fbb043d8351c2fce1f8705ac879e42cf2088d045187c543f7a37d92d2a5c7362fa60e5d048e87fd413661e8d0ff28328c10ce0d79053d85d1a8d9b1ee73b2a821ec19220afb06185cb36161217d3072e9a592859b0801058485f4c3d7617fb0b8385a5c819a16c106a4826cc3de23990a466c28c41c620c910b4890336100261f1058457d361b2e09b2b7a6c30043d824d8cbba6c7ce47aad574d8b8c9ac02ce9b0bd30b8a82e943f4a0d592de852d361b021ec1287a54d36170e0947259250d36184e092704dd821ec170e0947057d92f52ca9b3dd7040051536196a664cbca6c295458025b790618525363d3a56a5065a9f9e2c29b0bfb047387a74cf8a1ead33268294c3ea20bf0b326c7a74d7e256a4bd26c32d498f15a4db4fc9df141b754a4d9da782cec3e760c8b04c582f2c15561e8b217c53136196a1e8cba26df634a5e1544d866e85f4c9f1a1763047197e34e7e2089705dd8359cf60a67950bbf57e36144a50b50f8f53e36ea0a56c929c69ee34cf2a09aebdc6d23243d6217b115e987c4c145d538db4fc92d248b89438d8b48889a2fb1b16a7183082372db1b16f92f585363618ea798d1da782cecd8ea1f3abcc6dc3d414aa0c9504ca85e542df21ef9058485f4cfcaa09532c0a93034183a1f6d046e8339c15ce16e70f73826ec17761fbb043d87aec1b4e0d1704e38359c1af60c97057d9cfc4e61a4f0d368683294e80209090f5885ec4be1b081f0f89826129e1b0801066e8235415aa16d50b5f87cf41c5a0913197b5cc3610020b090ff08204414820ce104185b43610020cdd0be9984341b7a1f43046185acc3d9e16c105a8917d41319610d840082c242fa616a3290685bb413da174f05d7822cc2d820b5106c687a343f6a0aa2a906c20041612640d0460822c42d624bb4a606c342417a65ef50b775903619ba16a30fb68fa0419ce16e70f73826ec3f76087b0f5d85fec1b4e0d17050b8325c15f673f139fa822f42d7a0a4324f45cfd610020b09228c85b0416a271f522fa82e342f3a0b9d2c74835228beb080105b08298444ea49f58b48820c2e3eb0cdd0be985a8c1a065235288457bd63dd274011ea783964e7c20aab0b55836ac1916168b0fc58e6ec1c12166b060d831ac3e3609b104e087f0442020b7506c485ccc116a0e29044c8a402e1eb1f0b287ac33742fa6417504de836f43e8608c30b5987acc18ee1ecf26ba835fc3f62090905e5820ac19160b8b052d826ac2e367874a6bac2004183a1f6d046e997e419ce09bb0f5d8369c2d820b5105308263282eb08010584981d43fc2081105248392412ee0c310fbd82bec1376087b0b4b87b9c12a658b10fb6960542d6d6c7586458262c1556091b04ad9e1d288eb0c1d301a5e1d66fae0e59052c834f410420e0305ba581d610020b0938da82304198208b10b5882124189217cf04a992ed4b02a0d4ea5dac3374183a1f6d19e487eec16ce17e7069687c4c16260a8f0fde9c6142f620bfd069e82064737571b5840082c242fa65cb5057685bb413da0baf059f85d7419ce1ee704dd821ec3d760da7057d85b0416a20a31053087a32b96b40b504a9960543ebe1f6d1f408279c14f60d2739bc82894103e50b58bd8837a4737540b5840083374d26a08d5056a85b541b7e1f3d0b518254cb02a093f060e87db47d0263c5057387eec17760b670b538245c1c5a0e0d05068244c3d221fc2b49ac2004c46a0b6f04a0978d4135e4aa52c0a578d616120c1d0fb682374c78a4cb10f7387eec10f60d7b057d833845059523584f982a8ac46b0cdd0be991f543ec608e333ea97fc410021e9d0b3696a143f7617bb047385b0410c209acb01ac5a8c3eda08dd0b7387eec142e0c97052182b4acfab57950bbf51f563e7263d4bdeac2c2411ba4cb1296252f56186216790f4882d62c7ab65d521b8909a4bbab0d6d2c585b756175a0b8d04f98220c154565d584008254cb02a6cd520ea82d443ea216c119eb9915283ab56a5068482c2419ce1ee704dd821ec2ff60afb061887a442d2274010b778352412121ee90514826c4bb096cd5840082c2419ba16a3060e87db4ea0a56c9046e932c4c58a16c1067387b9c16a208610530826ec10f60d17057d830c42d220d49113a85e74112a081505c6980641a060aa2aeaac2c2411ba292d067387b9c1376087b0bfd82becd2ab) (ReplayFast.packedGroup 6 0x954b491c5f4c2eca1f15054a85a54acba74011da79eee49d860953246487ac4a8aa1e7f0f369208c98460d9f05f28835c13661f1d061488bfc2d2d4c238b8c9b404f04664238f6082704f58578238b8c9b4042f6268e0a411c2f4c1b6647c30b8e85ccc1a464bc306e1824d43ee6172d16e68215a8f870d1304898247c10e21e7ea5e1d570c13de17c31a2c85e5c18ae09bb043d82e1c1c8e25c0aae1c337483860bfd3f8c87ef43f460de70661826ec2f2e1f72a0e1dbd0c180266991f3f909029d8708013b61c284414421e9104f79eb0eca9a0aa12c61822641c467f19052c87e8c15561eab0f618322c131676b105d582facf1872c050b8a5630e17a640ad37a1839641a4616ab0b9985a2c18d62100b7a1d02b41cb20aab0f55836ac1916098b0fc58382418360a5b0f6d87c6c412a0d3cbea1c2004ac866143061882884ca9a0c6121a6859e412aa0b59358287e1c10f60d96b0a1c7dec15f609bb043d85a5c124e6b0504aa5590e10020cdd0be99810c18621f7b047d826ec17760b8706f385a5ca69a16a705ac8318412f2654d04518328c1a421fbd04d98370c2ee60b0cb021c20042fa60a1105109953418c2167906bc8256416b20ca32f9687e1c123e087b073297d32c70708010bfd87fec180e09bb05dd821ec3ef60d470fc3830c416b20a210b3c83184ca9951838612828941b3e091f2f41de5a4a64a71853b41d19a413560b8b04159f5e2f5070db1048456a0e161217a906d483522e50708690ba69e20ac50773710be950a0e1612169705cb826ec14f60ce7050387d74e64a08dcbc41c5f14ac055883a75287aead1071fbb2441c5b9cad497083b04185a5aa1076cc9069e5820e13760ce73dea5fc0e16120ce70f73826ec10f617fb057d927d41a917b0384008218418c20ac4a581d8f14ea0a652531629ef543f760ce7057387b9c164e0c9704dd82eec10f60d170b4b8395c120e0917057d9a8f282070a5333b490f22bc070801066e8335415aa71acab01d2bf43dc208d70b6b838dc166e1eb70fdb859dc11f20d6d31e29d414ca4a1fbb05938325c3e167bd531628339c15ce1ee704dd82eec10f60b87068b85a5c1cae090706238245c15f6080105849a7f48d5a74ad0bac95cb417a21fa10fa885b041a920d210710824841a3a48ed061492574a60969fd840082c24192a09950bca85be43df25481330e9e274d53a711d064885a442d820d490b78889d295fb080105849b9f4cb7a08c10660824c411620cb10b588212418920b8f0f6785f3c3f020e410f859b5f43d22088f0fbc835b4978a1fbb05b38239c2fce6f4d066e95974769e6b950f4e8db641a9e1fbd060e824d412596d7d86b69e5f416f24bc50fdd8239ca2f9797da5e287eec1af60ce13c3e838c2a2fb6f4d0f4e826b414a6574d0f475b9f610020b090ba087d043fc208110608829241c920c7704bb9e534877a17950f7c835b4978a1fbb05938325cc0fa08313c3ec7dec15f609bb043d85a5c3dce58b0b03ed6ef417760ae72c588fa042d2e749d04dd82a9c1c2e661d048656ef62d4e0917330e83434121a0c1d3a4e50ef618621f7b057d826ec10f616970f7397752cb7b08f93cde516f6825a7bd4bcdec2c242fa654bd057685bb43dda0b4f046f87c2c2eba0ae705dd8359c1ada6f4d2b2e9d004cd323b4f187f923243d626b950704859fca4da6d79069687c4c1c3d54bd868482f4ceeba0e25049283494164a172504c785cbc14be1edf0bef838cce5ba1f0b06b694974f7aa7469316298f14ad920ce7057387b9c13ce1fbb04dd82eec10f60a7b05938299c16ce08e7064b8345c2d2e0e57048385a9c122e1f97057d8349c12a673dd391e83254132a16f90f7c9a8f6f13a661d354e5c8f6e95a559d0f669d274907a1f153b6e820042fa67ce904d9889d471b20861064899532907b08010be982554e2ba16c1053087e8418627c89050887a4413661f6f330e82474557e5f2d0ff75cf762f2a0c2505129d2b4ab3a089f0ff785d7c2e320871356e90504f0920e23052285f8cb21171dd8fd0830c2a3bb1ed304cc9fa6283bb0cdd2af485e4cc3720d0328845db7619ba099d0bc985ab413a6170328845ab7614b250811aae5cb76beba0a55064a826542f2a1ef9040082c241ada525d3dea98f14ca4a0ce7057387b9c3f7609bb05dd821ec192e6d1cafaed1ab49aba2c012eea5dd763e167e5cabaec2c242d2e0b97176b826ec14f61f7b05039a552a6bb0ce70f73826ec10f61ebb057d98ac29abb169705cb826ec14f61f7b0503912b2b2bb082b06d590be292bb1e95330e5c57610020c9107108d6d465517e5db12e8343c1b1e1f8f06b69cab2acbb0b3b0f9d8322c13160aab048d8256cf0ea26d8a92ed1b141611625d858485f4cc73a1f2506529bd34949a579d0bca9d004cd3248c9187f87ac4ad4a0ae735ca8382417761f5f29369b5e4138e5f0cabced69e4144a0c25040f8327ca64a4b4d06788326473ad639daad6835b4eb397d9d852c8396450c2089920565d676949a659caaced4db4f159659d866e85a8cf3da0c9504ca85e542df21ef9384e859bc16de08bd0b5e98f14de9a1fbb050b8290cd72a49e904d75aa762fa61fd10be89d274ba0a091d25d4826cc5872179328845d27610020cdd069099e241669789d860e9cfd4813a0c9137f65c276de9a6bed3d0e93c72813b73f1330e9cfd41922711ca78ec200416125a852b5287eec19ce0ae70f7385eec192e09bb05dd821ece7e217fb368ec241c122e0afb330e9c474192216910b60835243de22274b88ec2004161208310fa882d441a9216c1068e830a411425304b30ecd94478b22dc8bd0ec200419ba17d12d4287a743f761f5d0bf38325c19ce09bb06d38345ce7e2741938fa82e34176a17b50fde94424ca9a33d71b2882ab41c4233b6b7f6c2004e7e273f5069083884ba0a27231b288f162d7db7401246487ac4ad4a0ce705739ae541c1209bb05dd835fc2ee20907060e952b2f3db0801066e85f4cf5da0dbd0ba187d0c118678ad37a69ae541afe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe092520820ac4cb27f88ba45de5a4a64a7682b245c5ba41cb239bb39f082aac2f620c8b328a8222cfaf1408ba4649d00410e24612b785df4541b014f0b858485f4c1cca0c650532820bc5bd21fbb04739d914109a16af30449ef541a920ce70bce826ec2d2e09b33a0083824196a17930bb882eb2e21771f906e35442ef7aa63c5067387eec13760dc7041385a5c53fd560b840083344d366700b05608343c2e5e0a6f06b785abc159a17c5047c9ab4c2e1a480b383989b64cd32098b0f9d831347b21480b860095132e0170d0933f987a243f1e0ccf04e78293c159a17c5047c9cab2cfe70801066e9aeccdbe60cd5056a85b541a8252e9051f98be43f76614cb6f9d73cc2d8a17953d7982b3490e669f2bcf9c296c3d564668b4f9dd4243f7617bb0f93820049b5a57b32eaa57bce11ba6ef38fae8287458ed76f3852c8396419320a9939445ebce3f7e17790612828942d3e0a1f246485c642f626d00ae79c5f1411f26b732db98357c3f7e78f2a279dd2b48b7978f3866695b24c78a1fbb3a008239ce0e648c90b868313479a224d1070485dc4daf25c332f8985a7ab6e70acd2a645adce86e6537332398357aa6e74a4d323987efa86e762090f7c935ccd5a62036a6b9d49cc2f1a72733cb99c1cc18997973859198a1415de0bd3303987e8c3d8616c31ea79114c2e660a590b7282aac3d560c8b04c59dac417d6200d0b8a5c9ce8bf20d5ea939c342417a67473049285c94186648250fb75d1cec8e660250577591ce159a45f8a239c2b6c3db60c8b04c593eca90e77f7934fc5c1ce15367fb30b4d581ce15b61edb3fd9c322c1316088b27d9c296c3d56357eabd9c3474181a0c91142c97f142de96bb384df831fc159a45b30b62823e4184a5db3b21987e7adb676fb134fc536ce3f761f270bf392d24d44945b3bfbc9a7e48bf159b38fdd94a12d3670bd3063a9e74c1cc6096306b182d8c1a660a770f3b8273c179e0d6f0fef826fc15fe1fff06ff821a4be660b79052a85e543df20bef06b685f14c8666b990fcf85c7cc5f21fbb05338239c192e72332059c7c4c4ffd7f33866698f12be6717c53b995bcce1ba6634904e95dcce11f21f0b06b69882488664d32ad99c337414a643c90f698274c2e06768906d685fe43e261ecca699c5d34a3f21fbb05338239c2fce0c97321987e7ce466428331418339c13760d1735199d0643d3a0a5326e99c7d43da65a338489901c2d4670de505f2948cae4671ecd2081548ce161242833141963a460315c33866e9d0643d3a0a532ac490f22c8671f6522e9510ce112a0c25051287e7c2e3e6b9905f785d34bfa61f652ee957f4e10020b090bb8823c419e256a5067387b9c1376087b113a82bec17120a9138ee96782fba764850f825774e1c1244f907225374e14a651dd21e45574e199a1e9126d65174e2e324ec0bce9c2f4cdca60e4306a182d0c166617b7043b8333c2d9e0a6f04ef82afc11fe17ff0f7f821a411f272d2b569c2b6cc84a1edab969c7ce492a6080b070a82c54e9a60d6d06669634ae9a70c2505cf85c6414b250810bdc5634e10020b093fbc92f14ad924cb13dea9f6943f760ce7057387b9c16ce09bb05dd821ec2d2e09070b538245c15f65953064a826543df24b033f81820c417120c91113a87bc42d815953aace9f99412fd49538be28ee52e2a74153136c8285471fd41538f7494994122a0e58b729dca0c13fe0bff06db82edc3e9e08cf0fd78337c15be1f3f0fbf823e4ae260a55064a826542f2a1ef904f79c14c80a54453844c87c641a7a40ad1e418296ae0a70b152b2e8ed3ac0a71ecd06d65014e2f8a48c93a00959743d6209532d71951543cfe4d93048f87a942f6216e906d889b64e7c22dc104c582b947dad4d938684820143e265f1306cf8294c3da61f17044b826ec177617c704e38361415d20e5939f082aac2d561eab06d58322c2d16098b0fc58382411160c6b040d82aec17d61f1b0bb882b141632489305d285e945b820e2927385224e1a125c7106c48d01411921749327657c4e9e821f650b8c826c4f5415713a57196c4ace271fbd2389c228c3e060d78ad89c254cc02653130b629460aa62717c525269eee42f1a521322d295d743ef608fb067d9850cd60a09bb05dd87eec198e09c7064b9d004b5c654552464879fc3d627213048f9184e2f626699187f83824a4da6d78b909c7c4cc9115213872a82a54b50617fb0403826ec3f761f170bcb9d004b5c654552464879fcb14647c30b8e95da2c0271e9506ca82e543e2a17c504a695d74f3c617d322d287dec137617fb377c82c241cca0d6505b28247c13de0d490b74828a4e7c22dc106d88e6eaf3c77ae3066e85f4c8b4a1f7b067d826ec3f760c9728848274c3da60d0306b9901c410ba09b2bd71d2934b5c754550f36879fa95c71f3904a685f14d246565d3a008ed3cc9c67bb8a671c5c6414b174e38f48825947d9164e385849232412a651830f58951543cfe1e6d273182e541caa6b0530a185a5c3d2e0b9704dd82eec14f60e070f6387f1c140e456326118367c14a67b0332a68324418621f513844835228ac70801057287d941c120d9f2d518294cf606091f32a687c4cdcc7092106c25398e17a617d33fd19498c2dca173306d99628c13660d9532d15498e10024c2306cf8294ce8c658a33b619208ae8c70bd30be985a941b2a72a30b99823cc13660e65048f85ec443ae26d8bfd1c33742d2e1e9704cb826ec17761fbb0f8b87f1cabd243a326118367c14a6619921e450e8e19ba1f6507048367c2ee20a53106f90f22cb470bd3047985e4c10ba1733395182b941c125aa3048f87c4c14ca1ed30f8b8325c13761fbb2166832447d915aa386d885ec4fa2a2200b951c337498465d2306cf827bc3d22096506328fb243f7651092af487c0ccb6158a38be99348c13661793042e91c8c12aa0c270713826ec3f760e5728848ee64abd14723ad41838243ff608070bb882eec3f761f6704ab95524a2115d238f619908c84814d238b4b82e5c13760a7b06138281cb506) (ReplayFast.packedGroup 6 0xce70fde8299c11ce0c9704dd85a5c1cae42bb0b4f85c643eca6a9b0b8a87a942d865620a15dc5f4c184a0c5316e48274c897609b304899c8ca89770be505ce8ee62b1777d3b0fdf922ee86766225279d92f6c14b237d7394c57cee13666f3b8f669db729e770bd336ed834f414b20a5b0645827ac15b60a6306318c6f43d72764aa19dc388c9fb57d3b8fd682f4c9476094305a185b7417ba203736ed82b6c2db61edb06ed8396414b20c8b0b458262c3f16088b063582b2cc136080f38a9837bcd4771ef92ae9528ee97b60e59052c9df6cc44a4fdb201d834f414b60e5b064585a2c3fd6091b050d9c0eca0760d74b81dc20843fa9503b8bd082c8c1169403b8f3e82df42fd248013cfc53f6ec0e60c62bbedc200c1c0616993a049a0241aea082106c052f6e155638390f5554f6e1116740922308322c1006252cb6edc2aac3d560c8b04c58296c3db62037069e5676e17a60d33063f87c2c9db6084d0f9c9fb6e7242319119a08c9229db70a0f317c988243f760c950bca96b6e192e79992ed952b6e1a124d5b0fdd82b1c1b8e0c972af49b56c8eb61f9f0ffc85c7c1932735b06c082a2c3d16168b04c5833ac12564f5b0bf8836c4cb114f5b8ff887c1411e209a51da051d6e19ba1f1306329ad6e5b920afd27345cd6e15d20de90b8f87c4cb6117d5b864c833c4e4116d5b84f29e6629ab7080704cb8215c1aae488530dc979a2b2b7715306f75a56e144a0c25068f973e4173d615b99749631282b746693fc485fbabcb7088b052d8d5fa9cb70c0506fc5d96e1916098b05c58222c3d560ccb052c9826c1cb1725b8f859316aa4b717c52ba55896e10020cb525bc837c4d11216f4a62dd582cfe35745b8fa69fb12a8b70d0906448357cc232439b2dcd8322c1116789b3ccd87aac1b56098b0fc58232c3e360dd105e087dd28f3709eb3fd982faab7370c4b0ba582aac12360dd1358487c42873747a13ccd8222c19160aab048d839642eea09e932755e66ef1360d810f55836ac13161f8b046587c6cb0617e9b868487a942dd20e5939f087aac1b12098b0f728fb5ab53727d705f55aa6e2e320a59055587aac1916098b05d5859ac17d60d5938925d26e167669690f9d5926e3e76098b2c8c5e26e1cb20a59304d8232c13160b1b330c5826e1ba247c504e85fc6e17a656eb0b629246c1a6609cf0507833e4184a0a250fcf85c7ca16a6d1b3912836041356230f36155b46e11161e8b25208322c131608f105e5824acf5063b40a48dc23e4e036178d281587eec3e4e0a67047385f9c1a12641b350d87a241a1e1f8f39565a86ee4360af732f55c86e109a574b0b978297c1abe0a2525a487fbcaf564a050baf5906e14de0abf0407821343f7e481ba5a49a412e0370bd32bf58250c1a860ccf04078218c15b62a35237555fae1a120bd33af583494164a098f061282894113e1fef2992942d41b020cf1064c90742ebd76eeb34f5997ae184a0a25067b97a0c11ed69eba2258322c11160a5b059d91bac7b217eebbe4295b2496916eeb868787e3c1c9a72acab75c393485d566eb8fa685aba8dd71edb06ed8262c3f161fcb056594bae1c12776b048450baeb71658eb3755573ae2fce0c972994533ae100e16e704cb9ea92c9d70d3d33bc8380c557958eb868482f4c124a0d2505928263c14be16df05ef82bdc19f2476abbb5c374413a209c11c5351dae80d60d5f042695b24c78a1fbb064b85f14c2324c6b393587dd42eea616b064985d4c14a62dc9044f821f41a7a0e0320a082912c2d71ed328848338c17fa0d3d05be827541cb2175f0b5587c4c2d161fef0fb585c12e4d7091b0b8d87c6c19160b8b0fc58222cb2b94c6b866e8374c13a60c933cd58314c3f261fbd2b4285c4c2ebe57ab0ff7501ae161217c52dd587eecc0554fab840083884dcc557ab843882424179625592d2556eae2fce0c97328492d241ba60c9306719e6acb18a0c530fc987fbcad0a175f04389f74af3570cdd044f9774c19e255e9042985d7c3f7a50c90b8987fbadd576aab0fc78333c139e0d77067c85f14e5595aab84269ede2d55717c53a5552aae1c4e16e719e487d74161217d3277c8b7a42fe66b30ba55da4ac137e0a0f067c95b24c78a1fbb064b9b4ac18fe084d22258322c11160a2b2b9598cac1b01572b86848a27445b23bd90fba838a416360d8904c593fc2c6576c2b0fc887f2c54b22e58b695d2d24ca120dd33dea8339c1376169731a4976cad2570bd32e158250c1a860abf0407833e4ec561fbf2715d07e4a055762b84268218c3db6423104c58a274a4616a2b8f6692de294570a2b04958322c13160aab30b45f0ae109a7bb8ae15c23e490556c2b8684824241c1216a106d09f45414b21749372587aaa9057574b04fb9ff2aa0570b093015c201c2dce7c18bfe5c342419ba4a4d3a00923241c126ccb047b9132c8b9617c104d887ec4e7c20d8905fb823c4c6521f13067b87eec5b920b3d21e45172e4db20d8104c58222c15160d8b293687bac17d60c8b0b4582e2cb12a0bb10b65822ac15560d9b06e58266c1cb267990b668306410ca0d7d05be8e3cad9977185285a821c461fe526d3ebc5132e1b420cf13e8a8296419ee09ab052982e2c1056090905d882fdcc6521f133ef855d2e949a0d093a00923241c12594b136c99a64131630ff07258232cf296526d2c4a82ec41b121f11071482b42f297564b37855652e1a1217c104e0826c41cb273e106c487aac1c526e4b84c58232c15a1764b863985c52ac970d090ba4826c4714e0ad0ad25c2f2c10560c8b05c58222c13567f88a125c200418820d4131e29312e3f760d7b0f9382384ef15444b868485d2c17960dd104e8824241c12174904e085a841c522990b7c5c5c4c1a266de8bbc5c200419ba08d5066a85bd4147d5b8b8400833742ed21f6906748343c2e5e0a6f06b787ddc19f217c538c58265481160a2f246487ac4d64a1684b8c5dba2c81160a2f246487ac4e2161684b745c7c549e160a2f38c29922c105e096516f487eec104e748b049785d142ee2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab0b55826ac1916168b05c58222c145608eb0fb5820ac9eb67d5b3c745d65e1c2a5e97391282aac2d5609ab064585a2c17160a2b047587dac10564a96af4bc222c15161e8b064585a2c13160bcb0bb5833ac12564a97a5c093d6ae52f53253b7982aac2d560c8b0b45823ac3ed617db339385ec42fe20d81064c83112d12f0a3d0fdf9ec9ce4b617c50fd682b6c3db6097f06458262cabd2088b0f558396414b2631705cf9345cc7320deeb18bc2004b6660df10b6087b044db14d1785cf91d6c19324f71068f5145e19ba0d1307329ad6ad22f0cdd042995222e22f7df905845445e3f425226b08bc21a4db654117867c94baafc2f52850fdd90492dc2f561711605385e1002086105f85585e2ff608070503826ec3f760a7b0f8b85f9c172e7018b10bc8b04824a0a070fdd829ec2fce65092e7582e5cd7d14417b7d8933acd3f24db2b40bd2d24e2094817857a83484186a16c10fde82184c5115fe7a5a49c062dfcf0cdd0f4e8393499d656c90fdd87ef414ce08e7042982ed47c7d53e7a1f38322cfca143e7862585d2c15560adb04e88374414b20e590f8887a841bb240ad04018218ae3cf0bd30be9883641ac60b6306b787f7c137e0aff0fff87c2c2f8a1f833a3385eb43f5a7edb2f5382dfc3f760c1d05b385f9c192e7d670fca822543d2a0a25046e9cc9c19ce0ae704dd82eec2d2e0e570fcb94d9c8ece09b3048985f0cf8114767866e826742f261ff30f918e90415a553678be98334c68b24ba6beb3c5f4cdab655e90fcf9a34417de0af9233388b0411ba0ce705738279c13760bbb053d85a5c1cae09070fcb8349c83ba5a472ad85199e2fa617fb0ffd8281c13760bbb053d8339c12ae0b9704ae90774da4e09b2ba33dc9ac88961f7506458a2741116799ab433dce9c1a114867b75387d7c93f216e6b033d581410014067a38983372ff4f0cdd0be985d0c3e8608c30b5987acc3e1641a7193a98e9ad74f0ca30ff952e9e890e09b2b9d3c3624930a1f10b1d3c20043f5a0d7f0f4e8307412ba0ce70573826ec17760da70b5385a341a1a0a0d0bda87c842d8141a785848201ce54d5ea7a09298f12dd4f52990faf53a9e3e9a087ebb53c2c243e161ed30f8b8325c13761fbb0bfd9ca9e2dce4125136058a9e2f8a7544a153c200419ba08d5066a82cfc2d7e745b051f5929e17760be6a253c2934cc4978a78b81836b2b14f0801073082d843d1970a78f7f837fc3e9e35bea053c2f4c187a094306a187e0c677d772786ff8f342ae4f1f832d1359c9ea0d21fe33c245ec9eb78a0bd2ad93ced3ca04a749b067b5cc9e17a6096305e982d8c2e3e6b9905f75b49e19ba0a1d04898b7243da60cfd0f96838b2b24f0cdd058991e241659712784dd8339c2e9a56a4a093dca0c181d7e27b94185bdabc4f1f83051f5b89e19ba17d30ba18230c10fe1f4d3a265e89ee5060e0ead13c5edc14ee4bb8a513c341c10f60e46a913c200419ba17d30b518218414c26dd4a613c2cec3e760c8b04c582aac3d16582784ad8d5fad04f60270f6983674e2120c96b013c2c243da61f17064b826ec3f7617fb0b4b85b9c1a927aa5046e838741afd4bc78f85988243d3a0a550bca87d742dce1fbb064b9cfc2eb8f086d3ba65571e3f7608e733e25171e2d060ad2bce3c33743d760c7b3984826ec14f61727040b92d2413ea1ef5061a82a0c3f7956c784dd821ec1bce08a7288256b1e1a126147069882cc42e621e8906678273c149e1f0b3ea385e34109a63c53a82835dc3f7678ad3a3498b14f7aa0c97064a826542f2a16f90f7c8339c15ce1ee704dd82eec10f60d1704838245c15f61fad3c4e8253afa8f694706bb98be43f761fad04a7988242f2a406920d49a862d28f084d0ff882f2c70721fcab0a3d676ca88d41478be99bbc48d5a5d552723d2fc43eb976478fb285c642e2a0ba50f529ea82b48f17d30f8a87f949362488904d98364468b217c3051697412988f70730b8683132a88f0d0905e98254c3e1651870492834941abe1fad0baf91e1c15ee174d27c35be1e13ca4dd2a7c3d8ca4df621fbb064b9ce1a8f0f084d0b8a827ac17d6765b0bf55ce1e15ee0c1d046e9755419ce0ae70f7383254132a17950b7c87be413760bbb043d85fec1b4e6886a8c3c2f4cb176178d26438250c168616dd05ee87efc406e6ddb042682b6c2db61edb04078322c2d16098b3104831acd90f1ef92cad5321e81f61fad0426829d4f10d44878651986e2f10f740130399821ad10f0d1704838245c15f6409cb043c337497f6087d2c8c8262c2f560beb0f9d9441c14b20aab064590eecba0e56c931e287ef43f760c9738035741e19ba0c252b64885fc19ba56c931e29041c3f7a1fbb0f818325c13a55107858c85c64820f0cdd2b649d414c78a1fbd0fdd82b1c104e0a6704738325ce00e0c2506298b724b80e0bf735199fa62b80f08012d99827c41be216c10648936b4192a099532d882014fda17007866e833dc3d3e6209214198a0c10a61e9d064a85e5419ce09d30f69826ec1a065a32a5fddcbec113217190f8c9114cdbb60d3d072c99a64e51217c132cc87fc42ee263c5237d87eec158e082705338239c192e5b33042985fbc2ede1e9f23ad8274a8df763c50fdd90f2419ee6a3b0bb75cbee14b20aab0f559b76c1916098b071182eac2cd61f5b0fed82cec17d61fa3048190eec3d2616e53c619d4c281f77d7b05fe82264c0e60a59055587aac1916098b05d582cec17d663c521dd87eec2d3e0c2521e45f5eed4f66ddb069e8396414b20a5b064585d2c13d60a9b046d82b6c17a6669922298370415de467b333d82b44138616b93b25599eed4760df6a33dc7e8c164609b91ee55a9ee10fa7fbb072c8df5c3cfa5e5b3839981cccd325919187f8322c3f46357f04c5827ac16460a8b0f9d85a2c19d669bb06265feee15561eab06458262c145608eb059d82fac2d361edb34dd837dc48c616c3351d82bba87770bd30b8c87d942e2a79bb0b999dac41a462c050fd15e6ee660217a534705a6ee19ba502b3dea95b243f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b21dd8367c14a643c90f6982ff419c65082ab37c20042fa61e91061882d442d823ed904909b55c147209130f8a971be955e09b2b637c5f4c1caa0a9506ca83154b5064d2322d7561beee4e686f85e9911cc8f360a6306318d6041c4657af1ec0831ccdbb62a72abd7c2f4c2e66649b2dc45eebe2d82612f06a45aebe1caa0a9506ca87e54c75f0c550be99dcbc2f7e64af0ffb96a0c9a4669b322d7c5fec3ff608070fd6826ec17761fbb0f3f87c5c2f2e0d47058b8255c2fce55e931579c7d4955e5aaf84d985c74e55d4aaf842e9fae2e55f091337449b55ac55f0cdd0be982344895e406704d987ef42e3a6e88b257c2134e14d44af8bc99d8baf15f0cdd203387ef4126a1f7d0586542be161217d3062e821741a9209b30f8e9d7a2ee5f4125116087eec2ff60a0705338239c192e09bb053d8339c172e17d30f4e82574183a091d2f9d554be427e4b48b297c200416120a31071887d4416a22736b897c367c984e620eb097c7c742ce27388bf17dc1cc189a6024b717c28acd492092abb17c2174d74d562f84a9988bcd60a17c5391787e5411f2542eb917c23e4a61e60ceb117c5a5c132e09bb0fdd85c9c2f7617e72882550be2f8a60cf051283094123e0d9f24e79e5a48f9e602fba4d8ed3a805f17b106d8836041b120c99047290744140a1714a3e7d4c94ede651830b5587aac1356168b04c582e2c3ed60beb041587e6c14da08710ff8833c411e20d81333b8b702939f2e7f04c18296c1cb6095b05ad8322c2d16098b0fc582f2c155609eb0675824ac3e76178b1da79933c3fe20cf104789ca245b824ccf8fcc9d33e134a1f850b8a5933e1a1217b106d8836041b120c9923f0838143f3160cfbce394a143f760cfb04038265c10ae704f3a7b9c43c9f1e1ff736c690d3a969f0801046287d141ac20b98a1a7d813c1b3e664f20a78294c13a64b49042182f9c3fce0bbb043d8361c3f8e16c70bfc9393a829f0b09064a8379474ca5788a727c23143e8a0df105cc5993e100227ff0b898344c3e263d3f04e992d241bce0be70ff3826ec1776087b0b9387d9c1cce1ecd342793f142d81684f84da837c41b59704f8f8b95b1c152d604fbfc795424bf1d7f8f8f7c97e3e13de479b3b2353e3e10020b0905e985f4cc5ee44a728828310c1bce0be70ff3826ec1776087b0b7d82a1c3d8e1f170fb385b1c1cce0cb50b7a820d4146a1ecd0b6082a84811e0c930ba98294c2f260d9f0ffc826cce9360db30b9983394991e091f0732826143d0a0d71048c85f2468b14c8fa9929dbcc1b020aab0f559ada41916098b378282eac17d61edb21dd5023e2fa61ed30b56836b410ba177106f8826cc1b3e0d1323e18247cede650010ff854c3e1caa0d950fca83154f38e52850fdd8201c148e17a704cb8215c2f8a74f728879c43e984e3b4ea887d8bdc894e510506218379c17ce1fe704dd82eec10f60a870f6387c5c3ece16c7073394814841d620fbb239aa6a841f08010f66832d42dea0a350b609103c1be24df0a207c2c2417a617d306cf87fe4e93663f70f6985ab410ba08a904d9835241b661e73068982d2413921733048f83464fd36173904f758fde16120bd30be98324c2ea6179304d9836cc2e660ce5277b87ab411520d4905a4837243d92345904c2827bcfd36091ea77bc2c242ee21f2906569ada41a9258a73b79837242fea2abf048f58bde2e4e08a704dd821ec1bce0a972ff35d3de2d0644a7327bc5c9c114e09bb043d8379c152e7018b87bdbddcba6e0e3706c78397c11f27b76b7bbc2cbc1b5e1f0b3a9b97a9c3f2a59b2bdbbc2c242fa617c52e9b825241c4a1f2505528277c3fbe1f890f85991dcd4ee617725a48379c17ce09bb05dd8339c174e70b6b0bbd9894d1061f26bf3bc20ac3fe20cf10478836041b12667786f4826942e2a0b8505825a9de3d760c7b04dd829ec2e4e081725a4827d4146a43c4a63bc27d43dea0c3531c4591de3f2a0c553ce394a143f760a470bd385b9c936e1683173f8260c14b6095b06458262c1796176b04959129c2e4e08a704dd821ec1bce0a9706e98274c19c66ea7066e8214c14a61fbd064f85c4cecae081ea4dbc3374e16e510525a485c9c114e09bb043d827ec18ce1767054b8374c13a60ce33753827343d9a0cb5042992de414a61fbd05f885bf41bfa17130550838e4103e43890477821c4d24970b786f382f9c3fce09bb05dd821ec2e4e0dfb0fb38399cdd4e09cd0f669896c196a1e9d25bc82fc42dea095d05fa9629aba6f1f0b3a9b87e54fc2d7537858485f4cfdd60aed046e8339c2dce09bb0fdd87aec1bce1f2728825f8de19ba17d30fa18230c2d661eb304ff948dc45821ffb05dd82e9c196a3b0ea91bc7c2c92996237851283094163e179f04389dbcc13560b8b2d42820ac3f760cb50ff88299c11ce17713515580de183a6e26a01bc35741caa095cafebc7f14c7ad6fd7840087e8418c21679291359f5e183a083507065ef5ec58a5bd78f4e93132d7af17d30b738265c9c8e33c8b1ebc355416aa17550b9b85e3c109e0caf072f834fc2e7e0cbf0f5f91b5c1caa22c10bfd826ec19ce56d704b687d34a53275c7071f55b5e187e0c6d27ab51b5ed9ae0c3f3db4835d416361f1b34048262c3f1608cb06d596fe2d9af0c753ba685eb410da0e3f2c6b835345c9158d7982998ca491af1fbb2b649372414ce08e730825fd5e10027b0327d585b029eaf7b692ca45dd5ed36609f6ababc2f4c123629b7058d5ed5e3f060d5eadabdf15c3f7d6b57ab93822da96af0cdd0bc9986e413a61ed30681823f4b2ad6d5786e99aa24b2ad7557859d87cec1916098b05559609ab2af0cdd0b5187ef4c2e20a42a8abc33e45cb1615784e98374c10a617932b425b95e2e9a0b76a72bc7e0c18fd76578684821c43fe208f1067883624e51209a506425c95eabd259270fde8214cf14d7c578fd6825fab8af08012d99837c42d821ec129f35915e13be6896a22bd1d6c2e3e759723cb8396414b2722504458322c1796176b056d8318c14c60823066192b6a8f2f) (ReplayFast.packedGroup 6 0x17e75fc074106eaae3b4ec820c337414a643c92d99827c501026026dfc0d0a0cc5060ce7057387b9c13760bbb043d85fec120e16a7048b82bed8f0374ad29b661e0617a6178d042692aac3f7617bb06bd8299c16ce08e70bf3bba05db020d4305a18333c101e78ad0fc19cb4dbd025b56f6c0f36055b031f83392d736063cea0a7554c087b343f5a094f0be29040cdfce6073261387a7c10fa3b4f0b8c9cbeb5303de810be296b1c769e0b3b0f9d8322c13160aab0f458256cc4120d771abf77a077a024404cf40c30750a01ee818bdb85d5c3f0678ad3a349ef5487be44f3067382b9c3dce1fad04dd82eec10f60ab70b4b8241c2d4e0917057d94db365030d0905e9824941a4a0b25051b8263c2e5e0a5f0b6f830cd6e020d5f5780827342fa67b57392d85f141c9a4aab0fdd8325cabd29081044f9ca5c3fde1f13228b9a09c2f2609b32c749c45b21030cdd2ecc8294cd51280818f818244c3e2665b1106b82f94b1d1af018baf87eb4f6ae725afb80c7d34b431b70186a692aacc222e7018fdd85f9c192e8701ae75994249692db01866e9c06410a616970fde826ec13fa0ce7057a822b43eb9e30184f582fac1916098b04459e7cb7a0347df060e8237419ce0ae704dd82eec2ff60b8706d38345c188e16a7048ba140610020b09227987a742eb28e010b60828841242f6010618923b44c0191018726950149555a101858ab0406769e0b3b0f9d8322c13160aab0f45ab80612b6ce01973f8d5fb1c03511704007d80610020cdd0710834849d5a23ccd300c2134ebbdc601ad639c96b0c0309815e0082abb74035ac72b05768062fa61fad049f9e5e5240208dd07168339c12262e4ec900c5f4c143a0e1d388b826cb04030809183f9f77b78030a690734825a41ad20b69056b87b5c121e0b0f0597822bc1b5e17af0437831bc3cde096f0480837743e161f835800720061a120dd119a09a003600308f93fff82c54769e0b3b064582aacf8d17fffaa5f9c7fca3fe17c53e3482aac2d561eab04d58322c2d16098b05c5828ac2cd60b3b05258232c17d61edb04159a2c4109a0dd104e88318ce28a480534335c7fe2d8a78f8a8ffc5f4c98fe17772fbf85e342f8a7c6905558322c1ada4aab3c569ef54ca4a56c90fdd913cc19ce0ae70f738299c16ce08e7064b826ec1776087b363485a5c120e16a7048b82bec1b6609b329b69bceabeff17c53e3482aac2d561eab04d5836ac1916168b04c582e2c3f161f6b040d87b6c10561f1b053185d341ada4aab0fdd8299c11ce0c97233f87dd42eea39bb070485cd43faa177104e682ec43d9a63b136f8838ba8cff0bd30fd687abcabd276b105d987b0c18e61fcf0b82830bc8166475aa63fc213418b20aab0b5587aac13560c8b0b458262c17160a2b059d8292c11960beb0f6d820ac1ba209d105318284417220cc3068485f14e28a1fcf3f5f966fc12aa0c2704dd8379ccb7e6fdf1cdd596fe2f5a1fad2b5f87abab37f0d090b5283194f89217150ba482ca41b117ebf85e985d942e2a0c733a7485ccaad7f0cdd04aa8309c144e0e2704dd82eec3f760b8704a38311cabd21739069c82bf4ce261758aa5fc3374152a0d950fca8315410d222c10bbb85fec3ff6080706038281c109a09bb05dd87eec10f60a7b042387c5c1b0e0d470bf387e1c172e523f0bd687eb4e0321eaf0be2829643d56098b046582fac3db6515706e88318c14c60b9105089c51410460cc30fe7834e42e721759057e9be1c1af21fbd06cc9fbc2a47f0d090be28296473760aab0b5587aac13560c8b0b458262c17160a2b05258232c17d61edb04159455c1ba2714537efc5d24d0cd4fdf858485f4c143a0e1d13ab51f7e2fa61f7b057d826ec10f616970f7397bcac7bf4bc7070750f7e19a27282beefc34241a620b312d55835daebbf0e4d38f35577e8bbe24d90ffb5177e19a269b30bd692b7c2d8a0a2506128247c1b3e7edfbb799d26ca64a0aab0f5591ba41916098b05d582fac8776686ea56fc5f14b0de178d053a859d4d8de70df0f7c827bcfb3a1eab04c582fac3db648df0fd6879fa91bf09cd33775c37e10020b092f2f85a54172a6b050b4b87a5c132e0d9705cb95d7413760bbb0fdd821ec14f60d4705d387d9c162e17bb0fc38281c3f5a1e7f3bf787a441922169105ac85b041a920c5d37eb5857e6b426ddb22298240abcbf17d30fd6879fcc93e08d1334f9917c2ff60a0704dd829ec3ef61f170bcb82e5c8b4a0c310f4898e0c3e2a1fe52d575917eb0be1e912acf827bab0bf17d3061887dec11f60cfb04dd82eec3f76094706f385a5c1cae16a70fcb8325cabd2539f3c579850c895e2ae8a9cfc2c242fa61f150bf287f941a9209b30f8e9cabaab3f08010584832442d2216c106a487bc42fca0c5d04d485c1c110e09bb043d87dec168e7d43225659a7e16121ebb06dd85eec13760bbb0fdd87dec1a8e08073678830c43d22169104f7999a4fa85649fa3cd981cca1de66ef04f787a44d63e491f0f5d85eec13761fbb04bd87dec1c0e3ec92256830c4c25e0b5106705ac7e161217d30f8a8359412ca74e306a487eec3ea255e9061887dec13760d170b4b8395ce3ea5c6ea48fc3374efde09bb05c385d9c2d2e17592a0f994bc11f60cfb1a7282eec3f7609070b438311c192e55e9069c82bf42f866d573af887c4cc25e0d18aa0fd207c18620cfb0fdd8325c97de55e8a40fc200416121f5105a8835242d82092130979289c147177ef840082c243ef60e07061887d4416a27baea5f7c2004170e0da7068b8395c2eb271f524f7823ec69ca0bbb049087e5c2d8250af05a89489a93df08010584830c4acde1f5105a88391c1a9216c1043d8341cc25d66efbece8f53c155616ab064585a2c14b60c6b0bad85f6cc9de17a50f528304cd9924453397d593be17a617150b7285ccc3d861fa327108d682a1df17fb0ffd8201c180e0a072b0b826ec17761fbb043d829ec3ef608470f8b82c5c12ae17bb38fa87e1c172e62b10bac959bc13de7d9d1ea782aac2d560c8b0b4582eac14b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa811048fb484413de3d4f3ece82aac2d561eab064585a2c1316166b052d831ac119664ef060a82e942f4a0d890b99821441a460ad1043c87b643f45d21185298200588220cf5047a92d241086bfa105f3826ec17761ec706c387f1cfeae4b4f3d8182a142d820a21051c71046100209d30f8b826ec2f8e7b037bb085b0350230801058482f4c2fa650454970831a4145208a916e0826941b6217150b7285ccc1b6609b30fc987fcc1046d3a10fd1827bc19860bb3071c82ba412420c850b6082a848711ebe18b4b87a5c132e0d9705cb826ec17761fbb043d829ec108e172706c38351c3f8e0ac70bf3963143f0e0a070bfc92d24123eaf612822a3a84dc5e96e0c2f0e0e85cac2091f2822a3a84dc5ef4e10b4a82e54d60a16970f4b8265c1b2e0b9704dd82eec3f76087b053d8211c1b0e1fc7056387e1c140e17f90f9ca5b8610020b090bac9d004c0e692e106a4828a45b820db10ff885dc42e8a08c506308314c173192e1868482f4c16920d89057285c543d4a0da504f785ccc1b220d2329d8834e3e9c3e4e104cb87eec14a66508f270c2c242fa6ef610fdd8201c2f0e0a470713afd842eca1f1504f282f941bca17150bac826cc1a921ea504f785f0ce261bf6184aa85a95aec21714f7b0c5f9d3941af618400bdd8528c216c0fbb0c20041a427204ebb0c200416120bd30be99d004c0e616e5057285ccc5b820db305a4836c413661ff10fc985dc4ca121fbb040387c1c3d4e0d5706a4829743fe609a9041187e84151a1fa30b608330c1a429ba0f2b0c2c242fa6fa612c6287eec100e0997042b8355dbcc21f150532831941cca0d4904f7826cc11e61f93052e981cda7421ff2ef30c2c2417a617d330ad82f941bca09b306a4981cc1b660d13044e8d165d7422abefd30c20042d2a0b95358282c2c2d2e1e9704cb826ec17761fbb0b9387f1c2fce4b49763082984f6060af5061a8f4fbd8c30801066e85b0517420d210b898ef5c15e9946186308200419ba0a610fd09f513f0c31ebb0bdd831ec13761fbb053d87c5c132e0817358297f9ba0c30c2506cf9e5a55f41a06186128289482b580618bdf8254cabbdbfa186f385a5c969262f7057a6be86144a47cf048f63e86192a09950bcab5e862df21ef9258179e86db1a652f064a826542f2a1ef9204e76e8618860af4cdd0c28841219eba184f78330c7a9e2b38c5d0c25ec3d8e4fab047074e8617a608230fd187b0c7a9e1732c1d0c367dfb43e30138976f68616121f29270b676861a9aeda18f85b06835b431f951160973acca120a0719ab98fa32b4361117380933ab4b4341253194716861a120bcb0555827ac3fe276f30478833c41306728939f087e64e99e0d88c8d0c5b3c14de0abf60d0d7a9c3f761f2705338239c2fce481af750c20041c420b70e750c7e54dc2d8ea184f582fac1916098b044592ba3cd430d090f82836c42f620d8914c8838ac2d160ceb3ead6aa8617a609534390838f4127a096306b182d8c14ee09cf4f908283db142b701063f67286b9d6634932846b28619ba17d30f5d831ece61209bb053d8314c3f261f17040b87ef4991209b2ec50c31d4109a4e57392d85f143f5a7edb05bf8393495561fbb064b9b56cabd21f9f34689115c17dd9f21b67c831fc199a7f33272b9d4143f765f33047387eb416febd0120a361c87ac42c62106aa82d542eaa0d370bc7832bc18be08bf5990c23e55c421ef7367c830fc3f060ccd3f9995b243f760b67047385f143e727bd5329298b14f15a0ce7057387b9c13760bbb043d8345c2d2e09070b538245c15f6c781071f87eb416ea091b058d87a741916098b4700828ac16760beb1da7978535c430cd141a0830fcf6d21f8320027588614d20d2f0457adc050c01c621847ca188610020cdd5940b308411aa0cd50b6a82cddf842725b0726b8884bc06424af110d2aac3f760b670473b6803f8431683072692aac3f761f27057a9789b98430801066ebd3042ed21f690474833a42dae0d0f053782104128208bd0b5e839359041a8218fc199bab90434aab0fdd835ec104e1f27050b8325d4f8216af0be985a8c3f060a43392d8274c1ba61fad04d795ba42d2e711704dd8387485e1a7c1863a85f158202e9c10668823855782168328446af0617a617d364e09ef5415ce0bbb0623940952382607323cd824bd138209b306d9b3304105e7d9d1ea782aac2e660c8b069185b941756166b0fd185c54580a75310b619114bd383fac15d609311b93834ea50b4b627063f260be50fa26c70612563c39187f647062e324141576082964e936e301303982aac19160bab21dd6bb062d062e7f04e98296c1ab60c93064582e2c155609eb05b5af303f58348bb5d60c5a0c5cfe09d3052d8396c1ab60c93064585a2c17160aab04f5833ac16d682c1de608294c125dbcc18b8c87d94148a1f99272d85c5399830d650be1838e3e983c14163a085e3495561fbb06bd87c9c2fce0c975060aa304116e6cf90bab6a30711824b4949a062306149e1fbf0be2a4303a18317a3388764306988e708350a06830619a28701045b8293c3f7e7bd50673826ec2d2e17c52202aa504e4b6710f2a2365d061a12e741869882cc43fe1c741e2a0adc05ea81fb418be287fc417961fcb06458262c14b60b3b0f6d8b9fc7b21d341867893dc326834aab3088a8d063f7617e756a060d063e9a56c926e492aac96921fbb56a0c325cb9d6db0132847d506116e0a4f0fdf98a9c1bede541866e9be2c2fa5c541b67c822dc149e1fbf0be2a2504e24e1696d4a0c5f9c192ea140c4a0dfccc199a56c90fdd8325dec82a1418b419c06382830c7543c0b59054c82572767208253c3f5aad80e720c7e0d1c8317c57b20d4f6da082686eeb20c2735d082b2415320c5edc199e1f8307269bec495561fbb05638209c14ce08e7064b9915b64836b570684ab1041a620b310b9887e0c2f8a725b3ea38ed3c98521ff0d620c7e0ce4b60e4d255587eec158e082705338239c192e55e94820988242f8a5b2728c37a1072202174d255587eec16ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b064585a2c13161f8b05e582aac13d60ceb049585e2cfe661fbb064bb63c58c420c25051285a7c143ee4f1b267a93c63fe208f1067883624e5124cceec78c5e55f6e198f1b92db1dc41a1209530f85b1884184a0a250b4f8287dac62e3013b7994c9415569b710645836c42fe217b10475836241b0208e5064c85c54140a0c44e3b8c7be5c1620aeefdb8c274d5d820a530b4f66dc61a12e3013b7994c942d5609ab0b4582e2c3ed67e76f1b8c200419ba08d5066a82b542daa095f059f87cfc18820d41051fa29c413ee52e90434a45c3cae30bd3303991e6c7a9e7d9d0fd182aac2d560d23064585a2c2e660a5b063585e94c9dd9171858485f4c854e7f330fdd87c9c11ce0af504a987c2c871a71173cbc826cc123a08dd067382b9c13760bbb0bfd85a9c1a920e0d06ce87f442d5a08d34818629c619a20e4d21259312d04e19271858485f4c15da16ed201b609c61caa4124fe38d81cc8f3666eeee38d253410fd9c71856692a23d8e30801066e85da43ed208e906748275c2e1e1f2f05d787ebc2cde0b6f042082504117a16bd7fd885eb580e217c5067685abc87be4a4d3e1587ddb80e31f83067685abbff630d096ed88b9fc13060a5b072d8256c16b60c8b0b458262c3f160bcb055585dac19d6092b0bc5aa085336216c5061282894125e0a2f326787fc411e20cf106c49ca24134a1f990bc282c13bb630e4d4cd885b14184a0a250497828bcc05ed5b18fb285c648f363301052c85c5415561ea506459ddc333631f0b04a9b46c416f20cf94390821a43eedd1b1e15885abc3f0617c50b51a8ac43eee72830434b20843df2082f3012829d42cea7d9d1ea798be4155616ab1da787eec1916168b050b8325c14b61f5b0bad8290c1ba609d306718324cd992615ed158c2134ea89c2b1863a97a9c3f760d7b041387c9c192ec4b1054a821a43eee2e3f0be298a9c125ed0c148e0712c790420c9504cabccc511620bc504e2828bca216092ec458c7ce596621f597d98a94c5c1637d9d1ea791e6cc0e67e2f055585aac769e0b23064585a2c3f460bab052d831ac2d861ec332779114c580a76b0fd98c5a8c19a209f90463821ec3dce7bd4e598c20bc3df208e0f998c5c34f7aa1ee7043d8231c2f8acd31041787be43eee62a76860a47046c7e092ee698c5a8c3eb21f3904fc83344a11216833f17694c62d062e7f04e98296c1cb6095b06ad8324c1916168b04c582e2c155609eb067587cec16d63b4f4160604c6183a08dd067382b9c13760bbb0bfd8369c1a2e0907048b9e273ac63092b21749e5a3cc6316c50fca83094144a089f0ff7b90c417060983173f8296c1cb6095b05ad8322c2d16098b0fc585d2c1796176b0bcd833ac1256178b46189105c15ed8c31a08b829b4b21208713ead9a623c863725b3b7994c942d5609ab0b4582e2c3ed6082b0fcd829b410e21ff169a082c13a0631fad394b640c645828720f018c200416128cd10ff08204418220a490f6b85cdc176e1781052087c2c1a9ad7d185e985f4d53a2168325a48379c2fce09bb0fdd825ec3ef60ce70f8b8265c11c20869061887be43eba08dd05eb832747a9e479b3ece981cc769e0aab0b558322c2d160a5b0b5d831acc9de0c150bd285ccc11e60d230f79826cc19267b08d4e8c5f4df5a2a6d14f688379c2fce09bb0fdd82a9c3e2e099704e985e4dada209b2cf68d6f5c196a1e9d05d3a794417761e9735f475b462fa609730f39834334da35ceb6368c7eec2f4e5bd6fd68c5f4d79a20de705f385f9c13760bbb0fdd87c5c174e099704e98374c890a091304d9827cc1b19bcd1b3eb82a9c3d4e09bb0fdd85a5de4a18cd18be9abd443e160b0b048585ebc15be173f04d985a5c3d2e099704dd82eec3f7617270fb385eec14ce17e734fc92d243fee75450bc69281410020cdd0f66832d4902daf51858485f4d88a2ca510f9283294154a17890fc487ccc1a9af651062a87a74196acd5125a48379c17ce1fe704dd82eec10f60ce706fd87d9c1cce4037060e87b34cf8a4b790529af6839aa3486704e6a794414a6815104dd85bec150e08470f6385c9c19ce17170f8b9819daa220af5201b8374c11260a350406830342d0a0d39048c6054613f60c670bb39385cd4559e5184e987c5c13760c670bb38f8fbeca356a50673826ec1bce4b492b528339c2dce09bb0fdd8319c2ece1f272af49241394a30d4d310b938abe4a3650931f4973aba4a362173402649463f3216ab0b4587dac1a9a6805116090494140e1fbb053d85f9cca125ceb05cbab68419c6e5412a74691462f1ac1a0e228c5ebc15be173f6080be184d3f21ff73aa282935a7221765064a82a550bc2805106cfbd4454521805186f28342416122e7f06d18296c1cb6095b064585a2c1316174b04f5879ac125617ab0b8a8294cca121fbb04038352416920d89042882b44c4d20878e9c8e2244132ad29166c885c9c114e09bb043d8379c2d2e0a9725a49bccb9b23d7110b41833d411ea4b4906218210d7f420be70bf387f9c13760bbb0fdd821ec108e1f4705538385c3e2e0d870fe38255c2f0e09970b638294c100217d30b51ba4443da616c105108248555224b4f0bac827e4c0e617f9059c8344c198609b30fd18208c955daa918be982be478b20b0d04b9bc443a5230d9f7a88bf685452308010b418b9fc14b60e5b06ad8322c2d160b8b0555827ac19d60b6b5e608324c13a61f1704dd8319c2ecef7610b608298410c20af5041a9814b11230a4d4b88b8244d3f2c0910ffb782462f763e9f565070247ee2216836b8885c9c114e09bb043d8379c2d2e0a9737997dc470bc20d954a8875c4614a6c410cb88c367df0c269f90ffb9d515fb422e7f24e78296c1cb6095b06ad8322c2d16098b05c5827ac19d6092b05b5837e4e69217190fb2823c4d1c2171505d28b7031a2308f122c47d4462e4e2357317b75446186adba0ca88faf84c5eeef610fdd8321c2f0e0a4706ab87ce56221e911e2089ec0c969264a70fe37c446895e09b2d888c342417a6175958e091e6cc0e6) (ReplayFast.packedGroup 6 0xab30be782ffd5052fb28db54c32bdd8e1d6a9840082c2419820c490467833b57e11faa9866e85f4db2520cc3665487af4137a08c30b5987acc18ee1ecf0637832fc13fef929126c8393410fe09530f85833b5ec51cca9ec548260414d20e6904b482da43dae0b0f0597822bc1b5eb1c90bd7762a76052db29639482d542eaa0d01061f9eda41aea091b068d82c6cd0120c8b0b458262c3d460d230b3582cec149608cb05f595d5ca2ae0dd10f8885f149009c729f638893653c91fb298f5f8936414fddb29866e85f4c18eae3290fb18238c19660ab30be7aa0a417fde329c69483554109e0caf072f834fc2e7eaac90676bf3253592cfc8c694c20041612ec7104a9ae4a4198216b10624b8f24119df92985d1b68237253d8c943e4764a7cb92a5c904a9833742fa6a2290f5e826f42e8608c30b5987acc18ee1ecf065f827fc49b21f0b043f8353419daa1017b14d069c3f760a6704738325c2f8a75456914a47042f3eda29c514835fca5e26037199182a9b145309cd0f668294ccf89d2298fca980dcc46e0d7ed114ec0a518520b550baa87afd98520c3f3db4900c41ae9cc29863ab00a31853ec71126cb90a42f9ee7c90727790a619ba17d3781487d8c11c60cb3055982ffc14fea8298f858353419daff08f814f9f253c91b029840082c2416820e490b9bbe6238053e7c906aa8213c195e0d3f0b9f833b5f992cfc98be2a9224184a0a9f354d85c648491e7c9f638b2f24119e87c98f9f87dfd7b9295c94de4c5f15d793d06152446af262f5aa488e5e4c20041612d8c9066085ac41892e3c98fc08390587930d4d0676a77255111bdc9858ab4305b4119dc98470825ec2ef609bb0b3d85d9c1bce0ca7340b657262f5a525af2e4efb254b9309810534839a412d20b690f6b82c3dd3930b2f0457836bc2f5e0c6f58e4c25bdfd920aaf0f85833b42f8a78f949287fb2618eabc00df64fd3241aaa0b550baa85cdc109e0caf072f834fc2e7e0cbf0f5faab253592084d10df835d4457ec800cd64c30fc1a9acac8d564c382cbfadcac98f85833b5f99217c5692883094153e17193b2396a6c14b1fcc9858a8ed3d49120b3b06128322c153e0aab26717d32771920b151da79be0416761f3b06458262c1556ae00dc64c5f15cae1d8c9ff24bd2233193c749063ab5d2521920931046790f7c49b20b76c864c34257e920d31059887d3c87be8200dfa4fb1c5ee9209ff05ff82b7c3e7e1f7f40307dd27f71224d93d1375d26110208d706db859dd4711c749f1a48235c2dae0e37059b87adc1b6e1fb70b3b822dcb44e1f0b0676a9143269361170bab78d279292ec714f24a7524119e525b68249e9333a938d490f9f85afc1b7efe48c6a4c33742fa6d9490fa18230c13fe1f0b292da1526181e0869056692533b29317d354a4832cd6c91a949df24ad9239293093106878363c3f1e0b4f0fa782b3c1b9e0a4f40a4c33b53b41fe498676b8dc37c93f4890fbf77927c6e2dc08cf24c5efc147e087f05df8393c14fee388db24d496c949a095375248257c15be083f0b7bbee24d3660ced6c447a92764920bff0707a9124d366bf88d924ff125af12c78934d987cfd00c2944978247f12748921f3f0ffba0184d3665a83040387eec2f7669f96244a512611dad0490f3f6912610d29848e224c200416120b410724b612618eef988cc24c2ddc1c1e09f77dc4831d5e911f049d4449460dc061d049a4649d00410e20bb10fd883824fa2a45cadfc4c33742fa6c78905de87d8c11c60a7f0676969355111d7898ffb82ddc1c1e0c0f63c4dc96d0f130ced7dc4e8e24147e087f05af82efc2d5e08b771c4833e41bee086949c4c35b4e4b5e38986b6be023471343df5ac4b9624fc4e1f770bab9049c2fee0e4d06b69c96c11f26baedac4c33e4109a5a271fac79626eeae0a3ed2c4c34241a620b3141007e62610020b090ba087d043dc21fe104088304414920cd7049b82edc10ee1e7704bb85e0414820d6d047ca39042f1ada89063a821343eae1f0b04349a6cc978a1fbb06bd9cc343f5a47df0b5b76a261a120cb74b848254c3e16cc895644b80c4184a0a25061b87f5dc602749b6b1894c94769e9c89cdb89b5e4805dac898b629d31399131f950be2b5f43e9130ced6e046d22736e21eb1043882cb42efda489f018aa223891309ff05ff87dfd7e1217beec44c2b7c1bbe083f4f046a22619ba17d35f8487d8c11c60ab304bb85f3c17fe0d4d0f85bfc26ab8e41a6df84c29359e12093705c79c3dc19bdcf09cb84879dc179e1fdf4ed0837fb2e13ab09043b85b3ce1ee1efec384c3425ce82ce00dd84c5f4c2dce099737798cf23561308010584bb42410220c11052482edd06121f95042a9ef5b0613dd09072ab1b44a509dd098f8592d133a137025066e7b4279c12b5090fa78233c2f5ef608da84c2004161270f7065885ac41092b1090fca82154d7ae552f066e9af5c3f761f270bf3931db62131f0b294287eec132efc09065a92d2496f20be705dd87d9b3c130d8f05978397db811ce09846b9c3dc1b6df609856f85cfcac5dd609856687d5dcc1317770f7b85d5c1aee0a0f0407b7023b4130e15068a82c54769e42610f9d832ec13161f8b0f45834ac6341a2098b62823e4ea8a5388fe04c32d4c9ee1ef4ee04c2c242fa6f8090f7682efc3e9a9271067385b9c13761fbb0bb38379c3e4e6816fc04e4fc416be9bf10bc69eddc12a617c50684a9fc5c0620c2505128327c103ed6313f6f8b9fc13060a5b072d82d6c1916168b0fc582f2c155609eb067585e2dc9e1a7f187058ed3c2f468cd13a4d83094193d9bf18f8585f14ea8a16f7043482b34f6ee588334fc64fc742020e4d4ed085f15cde20cd152f8839543f2a22c141388281c3f760a7b0bf38325c172ea14135d7697c6c78a1fbb06bd85f9c192e440563008b9fc3e160a5b072d8256c16b67bd5064585a2c13161f8b067382aac19d6092b0bc5826ec2d2ea1410612828942d3e0a1f3267b1683cde30d0906fb821a531e216830bc18b9fc13061f0b052d8396c12b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7d90fca85f159f51f7d98fa697a9cad927344cbecfeb64187e09530f85833b577b1fbd98434921cb77b317c567d487e543e9a48d72f5372f66187e09530f85835b523b21ef7043485f15fa323b4f059d8322c12360d7505ba85e343f5a0e3f3f999ef64ea0a746931629ef543f760ce705738239c192e09bb05dd82e1c1a2e0907062385a9c122e9ce8c8ecc21341aea091b068d82c6cd0120c8b0b458262c2cd60b3b05258232c17d61edb1da7827441ba217c538a2920143e21fad9840082c254cb2e659766c83304126216b106248235c161e08cf0f6785f3c3f020e4105bba736449b20e4ece6cc31d58791ecd9ea6c839a412d20b69056b8243dd391d4d9866eaa3643d7a1fb70567827fc181e98d95300821fb31b30c7527539f8db51b3d0d906db87d3c3fee1f395a34743675eb21eb705a782cfc2dfe17f777ac85eb5f7120c755f247bd674c02dc08d7acc342596b20d3105988363c3f1e0dcf06bb87c2db6b217ad0676a9624149ddb59d5ac8293c3e9ac1a0d5acc2135f681cb59cf2ca4565d2b20c750f85a8d6532b20e0ed1acfee254202bd59530085bdb7ab3995904fb87eb417ee0e4d52d087eec1af617c552ac87e54880a5446d2acd1014b58e0a9506ca98ebb72b34b5727ef9199b32b3084d1adf7a56619ba17d36f24a79243ec608e30559aa0a322b30e37059b859dcb44e17570bc682135db4208b6cf2cc5eb59cb2167743c4739672cb20c755fa4a6124109ada08cb2cc33b53c91e6598668b69634cb30801058482d041c921ed76c2476967d732080b070582c54769e0b3b0f9d8322c13160bcb055587a2c12b69c5904988235c161e357ece2cea16418eabc0134d985eb530b20869722ca51663f6ea798f22ce1c241c6e0b370f5b859dcb44e178d69f4661661b6e1f4f3aab6a1677f3209ff05ff836dc3e9e17af0f9f87dfc2f7eff990bd6aa523ff33a06152446fe66f8d2e799071b82cdc3d6e1fb70b3b8d60c116e0ced49a4aa223cf33c79953ccc2b3d4201c799d0808363c3f1e0b4f06e7a69a4149deb99e9cc824c4169e0acf04a985f15fa31d399840082c258d320cc10458832c42d62084906248235c161e08cf0f6785f3c10d2c199063a90f7c2f5a1f0b0fd68353c2f8a6e57066eaec243f760b67047385f9c192e72570612828943d1ed5b10547706661a120e4f0566833b52d3216c50612828943d1e0a8f2992928adc6029c88cb4cc7c2cbdf24ea506f371a662fa6ea990b59827fc2f8a174d4b8c7aa66161217d3604c82bb42dda1eed0f5b836bc167e1f7f0b7f821a541320c7521ef85eb43e160b5d067382b9c2dce09bb05dd87eec2ece0de706b3aa2642d8a0c2505128267dab620e1ed44cc33743f5a167f2af49a45c3f7a0b13067e838b34133be4905df70267fe3217c54b8c7fc662f1a5a277b8c8393417fe0adf0f9f8233500c1f7198bd7bfb24159a0aaecb8ce1c64121e0b2f0637a6c630e33eb190fc78257c2d7e9b1984a9bc863d633b369066e85f4c12a6fd194c6487d0c118609ff043487c2cff4edc70fe8cef9a5a6d2ad19053485b5d6d51ad19f90c838dc165e0e5f04af82b7c107e98c90434bcda5b6d21f0b0bd687eb43ebe48bb0b3a829d4183a75710f4e8339c15ce16e704dd82eec3f760da70bb38345c2d4e0917064baa8654c325a79061282894193ed5b1040f698662f2a16f90f7c87f451c02661d0586834d4ca99aa19a9ae87be5f8e208eef90cf706417fe0db70bd785cfc3e7e80614c64831d42f5aebc8ee0cc21a5a8320d550457836fd31921f0b0bd69780ba8330cdd0be9a6fa42ec61f630471859dc12de1ebf4c6487c2c2f5a63df57f4829fc3f5a177f04009d5c4bcf20ae70bda82eecca9a0d670710834841659afe9b4fc87aec137609670f8b9cfc415a60c250512833d410be1f1f2992928ad69119be9ecf483204150298c90f8585eb51ad2d3e9845b9fcccea0a7bd92aa295b24f7aa4cb1316287eec19ce0ae70f7d82d9c11ce0c9704dd82eec1a2e0907048bae3a43f5ae7a1055b767a7d9d20b550baa87c2c1adab1e97534830fb63d30c753f999d414f7b27bd5265898b143f760ce705738239c192e09bb05dd82e1c1a2e0907062385a9c122efae90fd6a73a41c7dfae985ba8246c2e360c8b05c5828ac10560e093b7c85dc566420c9504ca85be43df24b03113a998742d22711cce74ff9a5cf41ece9edb4a18041ada1f0b63009fcccf7b255452b6487eec3df60b670473ae3a610020b093dea932c4c58a0ce70573826ec17760b87068b85a5c120e16a7048ba1da42f2a08950f4a828958f0274ad775085d643d3a6fd732a68288418621f51127a61da798420c9504cab5e83b6d30c7579b4839a412d20b693c7cb3ea3e6d3de4959b4c5eb53191d369868485a043d02168906878363c3f1e1f4f06e7a632410d21f0b0bd6bd5a31ad30c7575347d5a6fe6675053dec95b243f76538d04738293d74021fad04a78307411ba0ce70573826ec177617fb05c38369c1a2e0c470b538245dfcd38fa14f406f9a62f1a5a27573485d343e9dae69c734829a56d518e69db3485d3415bdb6698ba682ffc2f5e173f0f9fa018531920c755104aaf23b4d3d6097534669a6159aea6984b69845d5111ca69851283094123e49cf06cf749a611c2097b0f4e832d4137617670f567f1a610020b090408830443e16cfa90fca835348a99f469872fbd22368d3faa90bb2828541c2a1f6552e4be1a308d30c2567d47e1a7ef520d5505aa85d54109e0caf069f85cfc197e1ebf054f98f5c184acfa9061f9eda41aea0b1b34048262c1b7208cb04e873ea618ea0ced52447dea619ba17d36224bb1c449b283a90f5e826f42e8608c30b5987acc3d9e09ff0bcf821fc3e160ced06a69069c3f760a670473b68a30753fea96394bb6a4189efe490f9f7b6a610020b0948d4832c4156208cf0fc0839043d1ed6a90f85833b4184a08e104bd82dec1376087b04c385f1c152e17453b4482e63235309535f24b1d242f5adc094de47faa619ba17d30fb18238c1966) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86911608caec15ee17fb0ffd8201c109a545b04dd82eec3f7617ad0fd682a1c12ce1f170fe387d9c2f760ac7053385d7def0a6156fc22e8e14192a09950bcab6e1415ee084d2a2d85eb43f5a175f0726a96852f726fb10fdd87a1c158e0dc704138299c16ce08e7064bbde16b8ae089f0ffc9ca5c3fde0c1d0f8991d6cad5a9d090f4276e1687be1ef90b7c85eb41c9a1fad0bafa96848fbe6fb10fdda9ae3470b93890bd6aca04144a0c250ff7b40c4113ded85863a823e412a60ced0f8585f15cb0a1f956a9c79617dd0a725b7cc2835352b41f985861282894113e1fef3b7994c942d5609ab0b4582e2c3ed6082b5f42833c42fe20d8106f482c137d0b1ff120e885ec4e991ee858b418b9fc14b60c8b04f585c542f46f70106a6b98c34d0b8f050bd6aea142daee704dd42fca142e6e0bb7043b879dc19da99f9065b7ca17390a084f046785b3c179e0ced072787e0df5b243df067c82ddb390ba9f97a4287cfc2d7e0dbf41827d2177e0ae4850731a0c141bfde485dc4287bfc2e7e99f905b685efb710bcb056182a8fe5810a99f905e98250c1a860b430bff85b7417ba08f9669c7021611f2e7b90676829fb7e0b0e43065f87ffc13fe99f90676821fb1e0bb3054b82832fc3ffef504cb82f1c15ce0b0caf06b7a27e38e0bbb05042782f3dea09bb05f582837fc2e7ef504f582e2c143ceefd04e582c7afd06098b05c1828398dfa09b3058f708235c2dae0db70fdbb0c162cee8305847cb9ee3fa0bf5050b9b8213c195e0d3f0b9f832fc3d7eb7f8fa82fc7e42d8a17950fca8215513f2d6050b678342411f2fad904c18b9fc14b60e5b04ad82d6c184a0a25064585a2c13161f8b0f4782a3c17960aab04f5833ac12561f3b0bc59933c769ea4f0eb02c20041612d4050fa087f8410220a49072482edc10ee0c7704bbbe625580a0cd10be987e0d38e20c310fbd82bec1376087b0b4b87b9c3eba4bf1046e6b0163eae0cf904a987e0df8d20cb6ea02c33742fa6a7f978028390c3e8608c304ff8303c19f2fad93aa287e0c2f1adc70f802f5fe5c00a9479067c85fdbc00b0cdd0be9adfe43ec608e3055985ffc1c1e0cf97d6c9d5143f06178d5fbc6dfe611f29338ebfcc7bfc3fee0cf95dfc69fe753f2dbf90f7f823e577f3ca697d6c76fe767f20e43047cbeb643f06087f05669f8db67f3a3f971fc836fdd3f1e3f9e1fcb97e347f3083f74fc70fe619ba17d3063aaa224d3f21ebb04dd87c5dd3f217630fb185ffc8b8e08f97d6c797e7f3f21fbf053f823e52071f9f9ccfc85ffc11f2f078ccfcc23e5b071e9f9847cb2ee353f30cff047ca51e313f308f9637c7c7e611f20bd3637cbbbe53df20e4304a18350c168608770b67a93e33df3aef97d6c7bbe619fe9478d77ce3be56df208cec77cf5be413feb6f98f85a9be3adf30953537c87c2d61f1a6f984a9a1be38df30a6f763861be610020b0942bc85e3559f20cc1065885ac410920c49046785b3c3d9e17cf0fc083905f5b216830fc18393d5112927969346b3e617a6df794a3ca63e412860d4305a1821dd49f309df055f85ffc2dba0bdd669c87bfb31f308017d6cbc3e43e8209775a3c7c3e721f2b0f985ff87cfdb8f190f9866e85f4dcf7217630fb182acced4dbf79ff84829fbbef30cdd0be987af4137a0e430ba187d0c118616b30f59831dc13fe94597d6c85a0c3f06087f0be28b9fc14b60e5b06ad8322c2d160b8b0555827ac19d60b6b20d3925343f7622c105338239c192e17fb04e9826ec19260aa72978835fd1452bcc10bcf615e619ba17d348bc8390c3e8608c304ffbeb6562f21f83043f6c5e62f8a754542a4645e619ba9479533c82ef412ee17cf0bff9cfc5f5b21f1704dd87aed08f20e0f733c831d4d3f2a888f33cc7e0c14fda679840082c2584f20cc104248233c2d9efad90b4187e0c1c9e847905bb82b3524f308693088a8d049105c279d63c87bfc3e7efad96e3cc7e0c2f7e17c552446b1e61002e7b90fa0be62568f31f830be2bdee328f309b70ba787dfc2dfee7b8c23cfa1e43e6e0c4f0f9f836fd8171e879e43c85ffcc54dc879efdcb60e5e0f30bd304a18350c168608770b678277c2dba0bdd729c87bfbbf73d7b90be2bdee526721eff524485efbef7308775244832dbaf7316cf315365ee693f2bb08f3dcf2ee43d6e0b4f06d7834fc167e08ff057fbeb643f06a098e5dce56e413020e6904b482da415ae090f0457821bc3cdefec90557beb642f0617c567d4a11a4144a0e2f0617983e43f3195b985e9b02e41c7a096306b182d8c14ee09cf0fef826fd02920c7f0f859395c2f8accb9635c85e34109a0a0f04349a6cc1ada75052f539ef6555421fad0fdd83254132a1ef90b7c82dfd4d730c97409871ae7a17217ad0fd682dfd79720869116082ea59d420e4d41388283cfdb61ffb0fdd82eec16ce0c9704abae56379730e4d5550a9684192a1fbb2d6d732e6184a0a250fcf85c7c8f2e0e5939128222c15161e8b064585a2c13160bcb0bb5833ac12568d1127ad82415cd41d0b986b69c96c10d274670507702e61a12933905408378417c20e37059b85eddf5b21f83045baece419da2e7f052d8322c2e9616d16d3485d5b7673178d0f85833b556122e7f052d8322c2e96fbd90568b982326730bd35e1c828f412860d4305a18333c13be0abf0b6e82f759a73e5390fdf87c2c19da9538ea9cdfd144581953986a6a4683ca730c7504a987c2d04720cd10434a98e42f1a1f8334d9835b4f8ae7f793f9995b24aa8a7bd93dea9d1a4c58a1fbb067382b9c3df60b6704738325c13760bbb5c748345c120e091773d0698e63f0617c504319a6cc15b616db0f6d85eb41916168b04c58222c18d61eab052c83964d2b66c874310608e6101e084d20536f0e7e8720d8f072f8257df5b21f837a3482d7be8739839063aae0e5b0720d5505aa85d541a021f8365ec6e0e63d02d8398fc1beb63307390390f40beb642f8a2e7f052d8322c17969740c81cf00e41aaad8c9051f700e72fb216836fec830fdc711dfd98f85833b412a6) (ReplayFast.packedGroup 2 0xe545053487b5c161e0d2f0bd7831bc12de8304f2a2c3425528a09310f448335c1a1e1f4f05678373d0609a945868482f4d4d0a0e25049283494164a0a37049b82e3c2e5e0c5f052f8237c19be16df0f6f82f7c2fbe0c890544830cc1c66ed8506af8254c3e1608f93dab85f15f08a0a9506ca87e5418aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 47, 65, 76, 86, 90, 96, 99, 113, 152, 168, 193, 205, 207, 215, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 90 ||| 2 ^ 96 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h47, h65, h76, h86, h90, h96, h99, h113, h152, h168, h193, h205, h207, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R3.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b45 b48 b49 b56 b76 b84 b96 b102 b103 b107 b124


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ff83c720ffd071c012ec38b80ffa0c5d022e042ee005c1bfd0fce83e701e761b9c0b9d05fe01cef0ece06ce86674133807fb00ce0f4e83a741070007381a7077f41bfa05fc1a9d82a700a7433f8393be0fd80c9d024e8227002761f1c0f1d038e86c702f67058e04fe80f6406383a3b0eec06ec834701477817606764323a09d81ed9824703b6402380db387870387435b20ad801fd87070207407d83dfbf0776057683bf40df809db0476007687db41ed83eb381db06db416da036c1d6d835b015b432d812dbc02d83cda0e6d03360dacc34d816b2026d0e360636e086c1afd057e801b07eb60fac035903d60dd6f82eb07564075a1dac0dad816b066b4135a01ac1eadc1d580d5a1aad0556017ec0558395a195808ade072c1b2d059680cb073f61d2c0d2d029604ace192c092d0096878b079660e2c062d072c0116fe1c2c0c2d0216833f013f6082c002d0fe683f301f370de605e680f343b981b9b02e60ce6827307b3783b306b34159a02cc08fd82960733404b204cc00cdc3e981e9a074d0da605a6c06983a9a0d4c054df0ca6007e8253402983c9b0e2c072681934349818b3829301164049a0858005987e607df41ef80efbc36f8089a084d0dcc05ccc009807321d980b7dc3f181f1a0d9903c602ccc3330133201981e99f83a600df43afa06981a9982a6035f405321c980c99c0930171a038d044c0ec6c01303e32057c0d8de058c0f19038c826306c66197c0b190e8c0f46e0e8c0d1904be805f079f60e7c067d028c0346f86a3069f4051a1c8c0c8d81230246414fa088c027dc1e18361a0b0d0e3e0e86c3c301a1a050c0e19e0c7c0619023e868602436010c1e0d07060306e1a0c087d0506808607066020c1c0d003e060cff0606020c81034103000330ff407f48203400183feb87ef03fd40fd207f41be982fa03ef40f7807d3c37783bd20bbd06f401dec3b781b7a05e906fa0cf4e09e801e90f74817d03ba606e819f504fa02def807d07bd41dea06f41af586ba02ba405d21ce80ce9c09d011d200e90fb407b4c0ed015ea1b680b69e036819bd0eb4835a015a61968096900b40f34e0e680669017a873d009a61c680cf5027a04defc18d011ea0469007a0434c00d03f520fa903d40fbae1ba80ba901d4876a03dd60da8077502d40cd4f05ba04d4806a43d501d5303540d5480aa439501953812a00dd411520d7400a983ca01ca436501653e03281d2900de815d065d609740175073a819d069d7053a0694814a43250125300940714818a068a7828a008a404ea1c280c29810a000a43f9038eb83f201f2437920bc803c987720372418e80b93f86720272403921ec80ec987af06b24159202c80075c3f6839920cc90264075ec01900d7a1abc0abde07b41bb5015e82ed00ed61db41f490cda83d2072f7065e025e806d43d681d6b035a0d5a82ad00ad7c39680e920cb5025a045ac11781e6a07350d9a059ae03341d490e9a8152034d6053400bd04a400a4f0524012487cf438901893079e039e86cf018d705c4051a80e243b10167b011a06c480cf01627e1d3c0d3d029e86a2030d604341fd50c9e82a200a2707ea03ea86f543910127b05ea06448122022278022077543e120f08070986c2004f41ba83c7b867502c2406121d080d0980750142412101dabe06d401090d6a82b5078260e080609016a873506827066a050481354041011ab006a0faa83d507027830201d540812000807f186fc02fc407e036ab838f077c416aa063c0df1868f028f4047806abfe1d540d550cf8827c007c61ef00ef1037886bc02bc701780e78833c40aa809e30e1e0caa823c02557803c07dc41ee207701b7182dc00dc43ae20d700571c32e012e20e55032a0d2ac04a802e21c540c55f0738022a821540ce0187b002a0fca810f41f280f2b86e502e54072a1d941a71829c009c41b2838e3c18e008e20871003802cac3f601f62083c003dc3fb8332a0fdd00ca0f4ac0f6037620bb003b1f876c036c41d2a07dc05b180a5066c4136201b01eb1c1d600d621c95064a024ac1128012a1f141ab1e0ab00f310d9886f702cc61d300d310298864c024c70098018a878c41c600c6305ee01ee877701457c1bb8146201150f0a070ac3860342a0a1502180418e00301fd107e8870501f461bd00c1505e801e8f020a0ee8837440ba033a304e800e887b403b470368000a86b441fc815a3016803f2817703347f0268046886f9417c801a301f20ef287d4433c80ea386d402d4406a2055019dd86540254402a03ca3c13c83dca0ee503280372c14a004a21c5106280228e1ae40851002881e406e460b9002e50ec80e72f836401644332209900191833907a441d2206901a91c052039220c9102720472c092001ca08900091e1f101f6507b283c401c4607641b650d880588e03100b650e88834401446091009dd01b20eb2fc03b81aca056500880f08c1c2032ca06110d080508e0210096500b287990399606641c110d320f6ef053202088099438c810230008063281190219700320fd287f841f480f4b0dd205d280e903f87c0fc037c20be101f0076ec0bc033c209e100f0036ee19a41add0770806907a9606e00ae101700e70f0670055280a94394815bb0652016e873701297045200528337409b811bb03920270823800387f803706c943eba0b241d2583d8014940ec21b600b61c324806c21d6106b002b0c32c012c201241e25e0e2406250f308398019861a600a610130871806897051206128118410c0084b0412001287f107e87c1eb81f420fc50dd005d0c07403b4207c502d00cd0e0bc403c504d0806807a860ea006a106e202e2f0d500550807140eb8054302500450802807c870790039087b1436b81d8b03620d6282b100b17e1cc40cc5059080c8074860d2005210c908248013170fa207a281d143688168b01a20ea28048078878351038840a8a06201a21865102884128816bb805100d743c8a0e4402218191069141488048be1c200c4502228211001161f840f8503c286e102e1701c20ec2830841b08084302c20cc282610061787a1075740d0a1a840a8580a1072140f80178381210021407821dc00dc18170067043e081e0bf8270007043d821b040ec181b006b04060a1d040ac1c1ab80582090500820e60c1980098208c00e05e06041a0500608281070160c041f4107a0800101d070da005a08157406800a830ca007fc81fe02507c32b802821e4104ae00aec3cb81c8206410d200520e1bf802410e2082fe0310603f804410efc0420f072e0020837e43f001f0302fc03c086e002e0701c00cfc827e41b0003f30f7c077c81be06be7e0af80581017c873e033e604f808f90cc08260006070f40032e83a0401f00d030d40054080a003de787200320409020880008187c003c040e000ef386970297436f203780b0180c0074041a000a03e090001010f008380018061a000a010100835e015e70cbc04bc805e438003cf3033c0d3c829e009e7871e031e4180204780879801e07ee41f700f7386ee02ee407721db80db9816e066e408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb054d8bca63f260ddd1394c22f416c62b2987518cca610460ad29194c2c2418a60ba70bd3824ec16761efb04838395c102e2cc116008367415da0ced04a48fa442fa53c2984298392c1a96174b06f98202c1216171b04ed8316c3db60ddd075187e4c104623c985b182b4a7b930e4b07044b7261016089a9ae4c37cc1016171b04ed8316c732121c985d082cd27d931f9d04da85d8418061f0c9d64c7e7414fa34c89964c260c1d0609be9e64c377411c61f929a64c25f42d6524c9849187c34125a0b729864c2b0c18320a389fa4c5ad416592f498ff9820ac4e932fa105c04ed2610e2098895a4c3a3448923789073a4f52610160ada96a4c3a346a933f2113508da8452930e8b0bc5837cc1216171b04ed8396c73213a4986ee8a9261be6171a9924c3a8c44932509056d4f12615860e389624c9124509209089224c3a341c613849851182dca5093278906a54c1267f120e589024c364c7f130c2b050585b6a6f1316eb13c4c202c1b153b8986f98236a57130c5305918f542471316c30b594f62610162d898415829626b130a170bce4962611520d309cc4c5e7419da3a0898c4c7e741bfa09fd05b94ba2618a61efb0bfd824ec157617270ff385d5c18aa179d05ce833b462e128898584826a442e20c5506768329c2f3a0abb070b4ac2618b6080b0b7548c26143a0da89e84c39641746082b1284c202c18b5390998f88395c2eae093b055d839ec2ff626b09304cca0412913a09860e85f4a54130b4305994c82616120c53073d82dec127608bb0f7d8395c142e09490be983874173937f1853a8296413d6090b05154cfc610021f9d05aa87d5415da179d1568827d253e30b3b0bd34c7c610020e95160082cfc1cae0d570576824ec3e760e7b0ffd85cec116217310fe48a3c610c20a210560483c616120c53113885e74173a0ced10b8825243df617fb049d82aec2e4e1757062a8c5c61ae617d290b8c2c2418a60e1d04d485f4c18aa0e57049d85c9a44e32fb105844f1c648e20b089638c33b468e30e1d0be9491c61af60dfb060b85cc412920ea905ce4bec63fce0a17070b824ec11760abb0f7d82dec194e09490b9882aa418a929b1860b8355c5802179c9f58c2c241af60dfb1358ca8042e613ab187428271c178e093b0f9d85e1c128e0b59041c4e2c61a120e15051487fc2416317a105d0821125e631fe71b98c24ec3dcd273184c785dfc109a33318bf688cc62eda27509e98c342417c217e10618494c612620e3106f08384414a2095105568e34412d20d690f57839bc1ade176f0fb782bbc3eba0c6f1ee88cb441be609db15e88316c1016082b062c4af4610a6258114d082e8a7ba30d4305c685db465a20df30bb582cd410ea17ed046a89d442fea0a9d1568cde842f4d32d18be58316245a3085305698276c1be60d9b04614e34668a23a5117288dd446d413f51844d8202c17b537518f5682cba4ea30855160083a741cae2351849d87f9a7aa30cb30f614b54610a60c5304e18208c3e1a0ad3060e8f9463fa617d29728c214c13e6225113504e94610a61f4b1f90889461be61f8304218ac0268a30a2f052e82d7467220b8104f982fcc1be617f306b587dac13aa2ee099c8c37045142087504658fa041669259185b285ae2732325811dd04a6461bba0b351f4087c6a7d231ee506d44ba4668020d089b48c342410a60e8b04c58362c2f160df30bf98202c121609f30fa5838ac3e56176b06f582fac1636171b04ed85b2c16560d1b05cd820ac1cb6258110b08c5843dba1f5305178297416ba0e5313708262470220de505f28368c48231f39052c4e0466dc20b8104888af8415aa087505f682cd419ea318095f0cd7847bc208a504614f78612da2de18bd882b226bc30ba304d18205418462ee10be0825b415912ee1859a821d26dc30a511a3049b861a12170906b28394459c20c0117304b3861702376106118268c1b4609b9060a8fd8612b208d9072c4dd86166a087506e087f041cb20c59060a85f9417460da3046182ce47801316193208ee8242c30c81067b8ee825cc30d090429826241aca0e511f5082e0477421f531a30cfe8417461f19062c82ae411b209589fd0c30545f431f19052c4de861676081693d0c38ec15813ba184298b684108631a116c082b4a5b43085304d18368c3f0629a1847982b4a634308530421884827d430d6905b482ae26d4328a115c049a8610a609f30ff98382c1be6080b048587e6c17b60a9b1a904a2861a122d411050cf50413113f21842987d2c19960acb06f98202c12161f9b044d87f6c6a4325810569823cc5b020da31090c5f0c1bb93e21867582bac2dd609eb06f985fcc1016090b04f987d2c2e3609db05cd8362c18b60a2b12c08d50414020e0104808b5047a8233411c608eb0417460da3055e8db0253830d0906cf82622438317ed0bb683a725d830a1d04a44db0618b208b907184eb06182a093104e08396245830a1d05768252259830b090bd4821a4129138c186848262410a6179f06a9837742f8609a30498834441185334186848890410a53d418728838c25a83091104984d50670823641074085f3c145e338106ee823cc4881364199208990612d20d69062c4a90658020b9c9920cf1045701224184698262278830d0905f085f84146124418be18368a70830d0904298317414ba095d16c08ce0457020e8905694ae0653020b8099c0c342410a60a8905694b60611e60b4305d1496063ee6082306d14a60614a20e3098c0c308c12a2080c9f40c5fcc3ed52e818bb682e342f3926818b6a839d2750317f3042d4aa0612b216b89940c24ec3df5228186ee82e041536090b0705492061af60dfb060b822c43e620b0905ce85e741d5217c904a44ac063f3609a29980c2b141d060e589e80c7c943e8a0e149a80c29e4157125018429839e45c02310185698840616ca082306dc4b8063e860ca50bec498061bf61f311500c2b441291320184a485d4415813c01873c827625803300106294d006170209890ff98202c19953001857985bcc2fa5) (ReplayFast.packedGroup 6 0xa651dda8bed42e360df30725833ac60320e0897dac377463420935100a4eed67d6a17f30f8d83774634229450751837cc18b60c4b04058352c6d693eb585258252c6d6b1ef1070449ad617820e589d5acae541be60ceb0fcd8a51448f20ddd0f8d85fcc11561f6b1e2a831d27e6b0a7106388378a6e6b08db056d85b6c1be6080b050585dac5a6b0c5b0f75894d618ea2479059a4a4d62f960e58989ac7e4c3d7a0e589f1ac3004506a1f2b0655837cc10160ceb046d85eac3eb60c750bc9882c43e252835962a831d415d61eeb0bf98282c10960b4b0b6d87e4c19c608e31c6a4b75651aa16bd066a826f42daa1f93046d8336c3db60df30bf98242c13e61f2b0425826ac2e960b8106028e35612e22e54946acae541be60e4b0f55835ac12b608db14a287e4c1bba1f1b054d85fcc121608ab07058e954170209d50fa68b95614120aa106d082ae274ab17c10fe082b54100a0de29e2ac2cd458ab09a10bd082ae248ab3b9506ee8ede43e3617f30545822ac16a20ea10b5c4ee5615fa0a5895cac322c3e56171b06ee8c684137216b904cc82bf416a217931124891e25d2b2f1506f987cac2e36309506ee8c68418ea16b90f7582bf4141616db0bc94c2561bba31a10b7e85ae25e2b0ceb0fcd8236c48f217930fc9822f418ea0cfd06ee87c6c2fe60a8b073a85c8c76f209a105a84d85616ca082307518296c642b0a0b04b583852782b08530715834ac1be60a0b0fcd85f6c5651201587518dd9418b52fe58429828cc194a3be58fc98256411b60df307154f7962fa60ced0bf6836724bcb0c530f7d85fec12760abb0fab85d5c580217d3067685aca55cb29f104bd4cb9610a61f4b0565837cc12161f9b046d87f6c1d461f931fb2c208c14660ad29bb2c202c2dd60c749db2c200416123665049d839ec11621f31054882b4411a209490560837ec3e76173a9b32cde9416112665863a85bac13d6080b04858316c14563465920883a8a48cb2c01062a4e19613d6090b05158396240cb1f130bc94fe961be62fa58be5821626f4b1efb048382524143a33a58568836a2474b0991057687f225b4b0a650f784d6963e1616cb059582b241bb2171090d2c5b6c14160c2b042c4da961a120d6504f2826243e920b329152c34243d7216b9049482d42494b17c317928236c1be61f2b044c87ae25e4b08530bc987e4c15fa0e130f5c87cac11560df30bf98a5141bb623689492c214c13e61ff306f98202c11b6294505ed8eda2544b29e905044c896704a177d0bc987b6c1216174b07044e0965dd20e089412c214c13e61f4b04ed828ec698a2ee904848eda41a120853066d82b6c2db617f304058282c16d60e6b0f758d06413120a2907148385412660ad3070987eca598b0a29070a4d3161a121f7d0bbe85e4c19b616db0f6d85fcc1416090b05b587bac2e960c75048485f046832254585c0833c4131129458fcd8236c1d463e458bbe85e4a5c8b08531a2283a8c2efa0dc30bc98891615a608db1622c37cc13b53445842987e6c18b60df304058276c15b60ad3070985e4a4f0b0d09042987e0c10860c4305bb85f3c18ba0ea30fcd8216c18b60df30bf98202c13e61f4b0f9582dac1a9616eb0704824246832098905148a216185209b89842c214c13e61ff306f98202c3f3608db05ed83a8c2f2609b305694b41610a63dc906f98276c15a60e0906a585d2c1016090b062d87b6c1d4609b30bc9488161a121f4b0bb58262414520e1507358202c2dd63e589ffcc342410a60ddd0b8d8226c15360df304058242c1c960c6b06b5833ac12b608db06658382c3f260e0904848d06413120a2906788385417020a330bfc829c41bc528f9866a8c3e6166a0c74907cc2d9410463b7897bcc9ca410a5377984718338c12e13b7984dc87cac11560df30bf987e6c11b61f1b07518a5e63f263179845e8377242f30853045e82d8c74f20ad2933cc264412913a7985b28208c1d4609b90fcd8b1e61be61f2a9a3cc25c4181124798611832341b452879868483824121224b906f985dac2e3609db06ee8fae419b60adb0b6d85fcc10160a0b061d839ac3dd625589f5cc214c3f2608bd0b5e82d8c15a6082307518316c101616eb13d4492e61a1208530fd5831ac19d61f9b04ad8236c44d21f930b848359419e20e1505c085fe414660a710be083a941bc60e75063a85d0c191a0b35075187dac104617f306ed82b4a68730e8f050785c3c3e1e0c8f0feb87fdc181e0e0f044782a3c17ee29e91acc8caa42fda2ad89aecc214c3e960ccb0565837cc1016090b0fcd8236c11361fdb17944ab661a120e090484823c417622659046d8336c15b616db06f985fcc10160a0b0fa585dac2e3609db061d839ac3dd60ddd12acc85a413120cf105c085f047cb30e75063a83234166926598bc987e4c14260d631c2c837cc2e360ddd04718cfa270b30ceb1134833c417020a710be082c3c18ea176d04d6828d42f9a08ad16cccdcc411cd3599842e85f0c49d217ed07048242417623c9904f987fcc1be6080b046d82f6c40313c99868489c641be60d6b06758236c6832179304c4833f419e221e8938cc34241c561f2b04ed8806419b60adb0b6d85fcc10160a0b05b5839ac18b61eeb07518d06413120d65061483854783309b9160cc336412b134198bd8821c4170209d5180cc2e8418e92019842985e4c3f260e1306b182b4c2ec633e9858785db4135a27510be682a746f420ce694f4cf5a42f862ee890f4c2e042f820c749774c214c1c960d4b0ba5837cc1016090b04ed8316c3db627689274c214c3e960acb06f98242c3f3608db0fed89da61d463b698bc987e4c1c262369841982b4a7ad30e4b1d2485d2c7852090b045e87b6c3f25216986848214c2e921f49070a82d9415a60b631504489a61c960c6b06b5833ac11b61f9319d48202c11d6089b06ee85af44f530e75063a83234439133a986848214c19960bdb04c4824242e9217b104388385417020b6505d082b4c18ea0b6304ea4caa610a609f30ff98382c1be6080b048587e6c11b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0904298fd8c1be61f4b04ed8262415a60d651ea0828cc642a0b8a9fb1c214c1d160c6b0fcd838c412620ba306d1832e410660e150f6c88b4272c7088d1bd18998c5cc6366304ef4b98e5ca20b809b31c5e343ebd26638429839d4747a0ceb0b7587bac3f060df304058282c13b60c5b0b6d8960446d21f929bd1c2a0412ee38cd042687f5a6747085d062e829741cba095d0f9e8eeb47ad232a907048242447862aa316de89ef45a452aa3868485bc4468617491d9187e4c11b60cdb056d837cc2fe6080b04ed830ec1cd621689d91c2d8c117a3c031b0a8da0c2f252d23868482e045b7a2c830bf087f843e1217d1107c8b08c19c608e310bc825c413b60df30fc54b08e10a61f93046d82b6c1be6080b0b8d8276c3fd60c5b1dd082b4c16862a4299e1c2be41a8923c386848214c2d7a0cbd1e6687e4c11b60cdb056d837cc2fe6080b04ed8212c1a360c3b06c5839ac3fd60c5b10b483a8c18460823056988d0c17020be10bf0820c4131a0cd51ace48d0e16020cf1115e4b50e1c76173b049d87cec3fce0d5715204850e12b235009f21c2b6c10161feb062d82e8c54870ea306118263244870d0904298f5a41c1209090bd882f04457a0c2905788f60c117a0b43135e87e4c41f2224491c1cb11415a53d839a4182d8c780617931b418208c1d462183862d8fa0e10162e838415839626d070853056987c4c1bb617f30bad48a0e117a0abd12d64b20e54fa27029a41c7e4c60061edb05e08e87261072da5070a4820e2f9a320d04738ca0459812703977e8343c1d1e080f05078243c2e1e1f0f06478303c7ad232a9070482424170208f1053882c3c2f5a17350bf68dff2780708db056d837cc101609db062d8bde260071f9306de8336c2fe60e9a9bfec7e741baa176d13a882a743fce0c17049d87cec3dce091704d3822b42e7a0dfd05ba4bbf61a1208531fbe82f142f8a0e150635839ac1be6080b04f98352c10560b81135a824227efb0d091eb48caa41c12090905c087b042f6222bd0614820c41d160d8b0bc5837cc1016090b04ed82b6c1cb62f790fc94a9f61a120be10bf087f841d121fd7041883a2c1b160df304058276c15b621790fc949ef6171a0d8d045f4aef6109a1f8d045f48ef63f6e094d04bb4b6f61a123c3d14de83a245eb929bd965e8faf4647a0b809f5ec2f04557a176b108649af6117a17431df24aaf61be62934995ec5c643e2522bd86848d76413112cbd86848a2f419123d6904844a2f66e6a08530fc982d8c117a3a3d0746824241c960d4b06f98202c13b60c5b07518208c15a60d09042982f142f8a082504448ef72747b0e75151ecac241745323d84f98a57417e53c3d8646891e456120e74921ec38ec2e76093b0f9d87fec7d620b7113ee4df76132227dd86d287f2277bb09f3064587cac2ed60b5b05c08a3742f261f93045e87af459ba38dd05048252c2fe60d0b0f8582cac10420dd90f884b376157216b9061182d4271bb1f850f894a37615b616db04058282c5a692f5d86848caa46bb23d69143c85f843fc20a01058087c2441f22e5d04844a5761be617f3067587dac61f12e5d992e837cc4cbb1f8b046d8dde43f25325d842985dac13b62179056987e4c16860cdb056d85b6c2fe6080b05058212c1a360c3b062d87bac48f228f91acec25c41ada1f2505994a67610a6082318d08fd4415a52e9d84298a7b41ad20b690b5787abc1cde0d6f0bb787dbc2dde09010b80831a4643a261d0fc9824241c96094b06a5837cc2fe6080b064587cac13b60b6b062d8275448f21763199488a926c3b0df30fcd498763db63a1d848585d2c1211321d868482ec4529a0df30fa587cac5bda0cdb0f6d85fcc12160b6b0ba5827541c12087104c48359418523ea096f6c7e4c1ac61f4d1586831ba53db08531f768334c4f093eed96b685f04529a0df304f987cac2e360b8118d08377413322b6d1c128a6b4504a1f93075187d3410b609d50bf982daa56db0d09042985f14104a16b896b6c342410a637ad05e285f143f8a08250444832241aa6175315ca8b7541be617cb067587e6c11b624790bc9891542f8617231e868a64414e937ad9ffc85f0c73593bad868483a04156216b1054485f3c145e2a2492d6cc1243f2539ad977482422535b08db056d837cc10161f4b14128316c698a0ea29556c3a345b1a0e551e668a2b2595b17c106e082424509209309456c34246a5a3a2d0bf087f841d120b77067b8f4c4719a0d8b0be18f5245e49352d86008294448922c4904c58362c2fe6080b05b582b6c42993a2d84298e7342f261f9304318b73412120e4b06a5837cc1016171b04ed8316c1b460ba312c08210c634208330b5782b4a5b9b0d09055885f044a9939cd868482b6c3db6080b04858362c2e9609310704824241b8216b112a64f3362d7a0cbd0fc988924174538cd8684832042fc21fe1074482ddc7a6220f9074585e2c1be6090b0b8d8276c1cb6216092a6cb9341be6294d86b58236c429b09d50fa687e4a5c9b0d0904f987d2c170216af1fc687e4c3e9a09d505b585fcc13163d41049882d2413113f8d86848336c15b617f3040582dac1b1609d51ea08ed225b1b0d0915a4839d42fc20aeb0b7587bac2fe6080b050587c2c1b160e6b062d82d2c12620da305d18242416921ec1044887b6419720e149786c5e4c3dfa08db06f98266a561b176d04d68c832461b17cb052c4f4361802380c9686c2d2c14160c2b072c4e4363e6208b10568899e2421b0e590415828ac1016090b062d827ac4a69320d94d885f343e760ae69606c5cec1581340d8be082422481b0df30be54e0361bba171b0f8d837cc2fe60e4b06b58236c2eb609d50bc987e4c3e9a0a091afac5bc43e2525f59e3a8ba5414ca3b751f5a85fcc3e360ddd18d08c3d418ea0cfd0b7e838d42f2608db06f98322c3e5622a4987ac33ac3dd60df305058312c169636b49dbacd9d418ea0ceb0f75837cc14161f2b0b8d82d2c1bba31a107048266415421eb89b3ac24d417420ddd070485c6c44eb0df307254f1d6756a) (ReplayFast.packedGroup 6 0x1f4b071587cac2e360a3b04c4825641bba31a106b2830a41c521f4306dc82b4c15fa1fb29523ce21c6f0e2e2b1c23837cc500e0b4313434e11e10a60c6b046d838543f260b6511b44de1e10a609331343837cc12b608db0fc985fe4117a0de314ce829c46d0e292517928ba1e15420b809b43c87ec5715268786848214c3e9609db14038262415a6085d0614883e2710f0d0917038cb9413120cf1061482bc474f2250706f9827cc500e0b81042e85f044485250784298236c528a17930fc9828cc6d052e0784298b8ac6c2a0ad31dfd82d8c500e3c0786f9831ac528a0e1506b288af2500f0d090fa587cac2e36098918d08359451093bfb8fc98236c19b60adb06f985fcc10161f4b061d839ac6d4a0e1490fdc214c2e021f011fbd87e0c10860b53075187e6c18b60df3040582d6c1a960adb07048d7d42f253f7b86ee8a7a42e361f1b0704837cc2fe60da10b7882a8411b608ab0bad8840440c9317b956d8395411aa207b15c5835a416d20d370bc787abc1cde0d6f0bb787dbc2dde29eb19f58eaea40f70d090429832042fc21fe105bb87c241bba29e9107c85c6c1136090906f98202c3f1608db05ed87e4c15a61f4d1d654eaee1a12085315c5825a41ad20b690bc7839bc1ade176f0b778a7ac2e122e1b05b28c4ec5a761f93041982b4c588a2d12969dc336c4c3a17f3043882dac13a9313b9e848214c111a203b130e824243f260e4b04a5837cc2fe609db05b582b4c2ec60c331bcd87b5240770d0905d8821c43e920c6f19ed8358c43b533db842987e4c11b60cdb06f985fcc13b60c3b059982b4a43b7176d104185eb43f5e0e8d174e8d0e255b70d091415839a412d20d6905b4838dc1a6e178f0f5782ebc1cde0d6f0bb787dbc2dde29eb0b848352467d62e1b063282d9414ca0aaf155e8214c189609db05698f16c3f261edb048585d2c6d693c5b84298358c106617630fb1831bc115e1ec513cd8be6e5a1a09089bcdc3a346b49279b868482ec41692218307518d66c5a1a0e089acdc23c44d35259b84e38371c12760b3b0f7d8395c3e4e2cc1123249a6e19722c9b133187ebc2f5a178d16094b26e1002088d17418202c1b16172b0418837643fee1f2f063485de4134a176d1db2836446cca243d1d58824ec1c420e7b0560823442e612e1b870a831ac1cd60df304058322c3e560d4b056d8b37412121f9312098aab41762087106b1822343f5e0c6f0bd68b04a67d70d090429827942e920aa504848e9ac1c9529eb8684893ac3f2608db0f6d837cc12161f4b0f9585d2c13120e0906b2830a4157124eb86848214c1ac6396b04848392c1a960df3040587d2c3e5609db0735826241aca16b91fb28385272d7085305d88f0ac5a560d2504f285fe478d63a6b86f987cac13b633290b5c4f1ae1a12085307458392c3f561f9b070483a946b560ad306ed87f6c2fe6090b045582b2c15720c2904c44d6ae1a120b09062987acc10460ea30b5c8350c3db208ab0bf98979411962cc104c4820a418520949041882bb43fee09910fe487fec1c0e093b055d8395c2dae2c011e95c5acc2fa52d2b84298b8ac15a60b650411838542d722c7906354b8ae1a1209db0fed837cc12160c6b05658e3ca785708530bb1828cc3ec62af304b84a0ae1a1208531cb18ab2c150217e10ff082ddc3e120ddd14f4883e42e36089b0484837cc10161f8b046d82f6c3f260ad30bb18eb2e3ec609709565c342410a62b8b04aa8a62c18ea0ceb057585bac3dd609eb06f985fcc10160a0b048587d2c16b6086b06ad839ac18b60b4b0b6d828ac1c1209090bc987e4c5096098906b282bc41c2a1f13051985fe410460ea512d983a8a50970d090429821c43f62174906f1838541066266495c5c214c170209f31954837cc3f0608430fcd83a8a53170d090429835542f6e174f0b8f85b7c13be0bdf0bef828fc3ebe22d31f198358c67e6320b1689837cc13b60ad305b28f82c1c2a17490b92822941212094b05a585fcc14160dcb0615820641cb13e0b8535839ac2fe6080b06ad8352c4a25320b8429820cc154a1763066f85eb47826090906a582d2c10160a0b07358316c18563465070a4cfce1a120853187985d8c14661f631579825c412120e4b06a5837cc10161f4b07358e3ca55e70d090fc58212c1be617f30fa5829ac71e7098906b28385261e70d090429895cc15a609db0fed837cc12160e4b046d82b2c1c1224530bc9495ce1a120b6504118becc12120e4b06a5837cc10161f4b071587cac1cd61feb062d826241c2a0ea3160c826e41ca20d5104c64bece73660df30be587eac18d61f9b070a83a8c2ff20ea512d9c2b641cb139b3868487d2c1c561f2b04c48e2cc6c2a0ea316828316c1852080b04dc820ac12b21f59072c4e2ce1a123333070a839ac10160d4b04158382418523f6104dc4ccce1a122c1904dc830a41ca20d5107048352c10161feb04c64f8ce1a1208530fc98236c19b60adb0f6d898741be617f304058242c18961f4b071587cac13b6084b048d839ac18b6174b07048eb4c13120d650614838547da60ad304118f0641d453ed38429834cc3e4a08cd04b84eb4e1a1217090ba48c20a45a708531aa987e4c11b60adb0b6d837cc10160a0b04ed839ac18b60c2b05d18368c4b020ad304998b54e48220e149aa9c342410a60d6318898b24c50a60df3072587e6c11b60e0912c085e4c15a61fdb048582b2c48a7098905788da0a50a70d09042987d2c3e5609db04c482b4c1aca082312c08216c18b60a5b0bf98202c1416086b06a5820ac12d60e09048483854185217f904dc839643eb20ea49649c342410a62d1306f98276c15a60b6512c08316c14b6080b05058352c12d609090ba4838525a270e4b04ad8944e121208710fd88378a622708530bb1820cc19be0ba30bd68316c10160d4b04848f04e17622c1386ea85db44105241384298978c6fc60ba312c0820cc47063f629bf1c342418b60e5b04058242c1a96178b048482d24126125e386848eb8c4b021f9b072d837cc12161f4b0bc58828275c7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8530f958276c435d3c1f84ed8b07e6c3a0da29a0fc342411b6261d06f987ec449ed201f8415821627fdf1f3104588200411a231e69df7c2b8c1ce237ae99f7c2dcc2fa523ef8f7d85fec12760abb0ff385d5c53df2a5706294c7be10a6264f042c85f2c3f960df30bf987cac13b60b2b1f5782b4c194a270e9277c7e942fa538ef8fcd8236c174608330fc94fdbe1aae3f9714d84ddbe10b2276f842985f2c10560c2b06f98202c141609db062d85b6c1b46316f85d187e4c2f2609b311b44d9be15a6266f9fd28276a74df085306d58276c188a091305694b1be434a1f929a37c5c9c105226089c37c5fcc3f9608589837c7d8c735e3baf0fc94bebe2fe61fca9bd7c7e4c1c0a3baf866d85fcc135533af840082c243e6208b10fa88334448ad39af846287d8c3e4a0c0490d7c2b4c7d5f082312c84babe1002084d0f98822c411a20c91056048abe10a60e15162785ae2695f0853046285c943f261793070a87d8c17660ad29b97c5df41bb9272f846d82b6c2db60df304058282c745d2d2f8fcd8316c1cb60df304058242c13e616eb0bc5888ba6c5f087d0b9e498be1ba20da89d17c27cc1b161eeb1117c2e04785f0a7504d0838c2685f0a9105fa8ab941161282f85ce831541c2e0abb06534bf3e3f3a08f515e782ef42e792bcf8fce85dd417fa08f49ee7c34243e96224f072882622739f21cf04004a73e15a6082304dc4873e1a421721041c4bb3e3e320899146749b3e16120c530b9d8b50c3e761fed06fd8355c53623f9704a44a33e17022f4904f982fcc1c16080b06f985fcc12160c5b05ed85f2c11b6175b054d8cc041bba0abd17bc83a8c1b2608230f894993e3fee17790f974a93e3fae17790b9b4893e1c561f2b10a14b13e10460aa505694913e7aee08449c27c342410a60bc505af833cc1c292f8f8684827cc3e96343705c04ae3e1d160d8b0bc5837cc1016090b0b8d8276c10560e5b15ab8fa3e5e6e0e59121b8368c14b20abd047e83772451f0a65070a4f23e15e20e6504224d23e130608749247c3a343ebd388f8fa58332c1be6080b0be58226c5e6e0e589387c7d0c1bb13b0f9ebb8b83c1be617cb052c87c8c5e6e1f1b044d85fcc101608ab04958aa025c1f0e2b0f9582aac16b60959047c85ae4188a17c3041182c4a481f0db306944e03e1d160b8b06f98282c13b6096b15ab838524fef38f719bb4efde13e61ff30705837cc1016090b0be587e6c17b60a9b072c8ad5c7def0ddd055e82e8a6def09710ff849bde1a120a5910bb85f2c15e20df3127b4b3de2e721ee906ec493de3e9609889c7bc326415320b8104f98382c1be6090b0be582a6c5e6e287699bbce9dc5e6e3fb69ebbc36ac17560df30bf985f2c3e362f37052c485de14b2240d0555836ac11f208449d3bc7c6c19360a9b0bf98282c12160bab0b558382c676d287790db8396260ef171905328fede14b217cb06f9827cc15560dab19dbc2e0411f216f104224b6de1c962a49195b496de2fe616ca9cdbc300c2f3129b78bfe85e62636f17a105c0486de3dd20ddc9f5bc7d2c19960df3040585f2c3fe638b6995bc392c16960df30505827cc185638b7852c822645f420ddd134b82e025e6f17031a6b4dcde12160a9b06ee4ecde10a6171b044d837cc10161f9b05ed896046a4e2bd0949bc5ba417013137855e83772426f0e4b15248f0da5c6f0e75053a8368c746f0cbd0fbe83772646f35491beb8f0de11060b0306ee4d0de18a20988921bc3a2c2f160df304858276c1cb638d697ebc37cc3e9537d78b8d8226c15360df304058242c1d160ccb07058da824baf0a5905698b1142f9531d78be985cf41aae1f3b058b4db5e18a60e3b0b9d824ec3e761f5706ab8f4aa59af365714d84d35e19060ddc926bc33c41c1138d795ab82e8a51af1f2b04ed8c40241af08010fce87da411d2170493abc21f41d093b5796388252256af08530fb98a68246af09db05ed837cc101617cb17a485ba41cb13157867882e0242af08b11572827d25caf099104fa4d95e3e7609a6932bc264411613a578ff685f4a54af398905ce4c95e5f2e0ac0912bc200416120e3b0f7d8915e15820c9104a44a15e2fc63057866185aca40af230904a44fe5e2dda17d297cbc2c241c76173b049d87cec1cf6260091cbc214c3f06084307514d65e10ba1f3d168b8ac5c512e27030be888a0c7c863a96934bc2fa41cb13a978bc987e4c3d7a293506f98322c3e560b5b195e8b372512f0e150635839ac1be6080b0f958352c43ce0e08958bce45c197a3ccd07468b7525a2f088d1e668a45c722f3e3516de4a45e2f1a089e988bc5e4c3f260e0904848d7d453cd2617930e87e4a742f0df3072582422642f0bad0b9a822b43dce09e7049d82cec3fce095715204805e1002092117f3c2b041c76093b06dd82b8257cf0c5b072d8202c121616eb040d89b9a4bcf16fd11524e79e1cd60e1494f3cfcd4170131e7854882b0243cf0da105508d4025dcf0b9d1b73c2074129126e7863a8263275cf0b0906298239419ca3ce784a48b39e2fa617fb055d85d5a71cf093b072b4a39e6ece09010b80825743eba317a9bb3c214c5b4e206715338c69c10860c43062e835741d4636870fcd8316c1be6080b06a583824121217b114034a99e1a1217e10ff082ddc14020b0119d18c5ec2f86324917924819e1a1208530fc18c69c2fc21fe1050082c04674624a518bd4b69e1caa0d010f80839742eba282a98d3ca7a41c120909189385ec4674636870be18a49417020da105d082a845e1a0e1312938dc9c1be61f2b199387ae26e4f0853046d87e4c10662d129993c214c1c5609db04ac8d49e3e860ad29293c3a8c18b6080b17a44c49e10a62a471d638df1c5c56361505698efec16c63c2b0f6082f04780e0e2b0b8d82564634217d907518ea04165537c786848bf9465ca2e4518428f0541312234304ac82bc417021f590be08f60c533a0ddd07518d8742e353ac7842989af47e8e0933066c8b0641c560df30fd58236c1d4a17f90fc94fd1e1a12085317158e11c1be6) (ReplayFast.packedGroup 6 0xc9905c054b863ec26ce0b170c27cc17027ce18538973865b6e0908b670c238415814ce185c09d3861d320ddcaa70c3424113e08cf0fdb82622b1c30e830bff5a3861d060d3ea470cf62418b570e18fce8224c16e6080304565fd8610a60e5504aa8347c17be1f5f0fda93a8419d616eb0f75837cc10160a0b04ed8316c2db6316eaeb0c7cf42e796d6186f98202c2f961ff3044d9a5828ac3093b32405e5862f7a0c12acb0c246412716961a630829641d320e5906f48377282c30a4d04585f98677120d92af30c375413da0dcca730c5cd41a597661842982b4c533a3c1ea330c2e443f917a619d6482f8c2f996a61842987e8c10c60d92a930c7aac13560df30bf9827cc3f964c6185c0827a41cb1546186f4827a44501446185dc82d62f0c32e3705d15618613da17ccb430c5e4413da1fc8b830cf40415a55061860b85e72c0c30e750fe083962ff43085306298270c13660b732bd0cf94415a567a1aad08214a8f431f9d0b9a85fb42eea1f7505ce87ef43fce173d049d8245abb430bd50bba5b686c9024da1864985f4aeb4317ed24d0556868b420a53395051686f14242a0bcd0cb4bc1b820930b4d0d2d042f3949a1842692d04173951a184f987fcc1be6080b0fcd82f6cb5414ea1867585bac1be6080b04ed8316cb5432b5706d15aa86109a4b413ea05ca861bba6ac1160f85c6a8543085305698bd7c1be6171b2f40837743f26224916c05e28613b60bdb06f98202c3f3608db044d8a5e417457f2184198378abe4309b30f895bc861cea3a37053a5dc86cc42472106f992c828e430ceb0fcd8bd7c4d026fc0a590c214c2e366921073a85bac3dd6080b05058316c2db60da30bc987e4c1366177d2f405a486799a0dc106ee824c41b16178b04058242c2dd60e5b053a87df41b456621842989cbc5a5e1f9305d18368c106608bd35605888618a60ab306d28304ab84308530fe182f0c15a62d8106ee5908615320ddca210c5db4186a0dccac10c39ec16f6093b045d87bec142e2d9ea010c38ec3df63200afe0ce9243f356fc1b5608368a9f8337a1046b5df063e060d0306ee59f061cae0d570bab824ec3e760abb073d85cec2ff633aea1e0c3424164a0e1504b29bb042eca0cf905718262412da1fb1056485b64100971c1930e83824683e0c7118ab5fb061baa176d0f7a5bb061a1209e504b285d94ae8166c18be98248ca8817ac1860e8248c2e196ac184299d30415a609db05ed837cc101608db044d8dcbc2f2574c184298370c13660ddd2f2085e4ab1830e2b04ac8a87a918308530f958276c15a6082305b2826e2be830d09070a829941aca5741867c826243f620a04bda0c214c2e3609db3b4052d06142e6d41045d8234416f61f30bea0c5fb4135a0b9cb6a0c7f9c142e093b045d82dec3e6208b105688895ad2830e13056952506122e093b064b5450610020a9104c88c95afc8328d70429579067712171ab720c276c17b60df3040587e6c1136313707515690616120e5706ab85d5c12761f3b055d839ec2e7617fb2620c7cc45d5e2a00aa20c5b4418a61f310bf6839ec16f6093b045d8299c1cae1ed7050b87c34580217d305ce87f342dca0b72a3c0c342410a61fc5067c5ae06598a0d08a5c0c5d2c5dd2090b0bbe87b6c2f257d8184298392c1a96174b06f98202c1216171b062d87b6ccd021792a4c0c3424156216b1060458606196e1ec5045b5fa062e6a1774af40c214c2e3609db24405da06c1020ad2ab40c8d443df5668184d98384c62f20ea2ad40c214c10660b631b9783a8aa503748104ce87f9c12761ee7042b83a4c1159748184d682eb42e7d648186298395c3dae33eeac40c9b3c103a2d42a440c8f241bb9708184c48935c170160818fc985e4c19c60e1306ee5bc061b020d6905b485da41c6e0d8f0bb7824042e02095d0fae948041a92750104bc821642f960df3150f5d40610a6306f3c8087f94407d79018684825e410b217cb0fe5820ac18560df30bf98202c14161f4b0425839ac169616db04c4838543f260a290bb18d1e2a40309792a005880618a608a706ab893bc18a96c018b638309c15f20944aa00cfefc4bfe40013000827947f4a085304ed8dbfc15a56001933789ffa8003085906158282c2db63fde93ffc214c15a63dff05d9886942f253dff870a839ac1016201e92ffcd9fc6ede0853044688dfc13ca366f1b7fc214c5f4a0df31d3782abc3d8a08af042c82c943f96082b061585fcc10160a0b05cd8316c2db6179304d98230c1d45237f8429899bc15a62fa506f987d2c6b3e08af0f6282abc12ca3a6e9b3fc214c60de08af0f6282abc10b2082b06158202c14160e6b0b6d87e4c1466228e9fdfca39c161226df141f8c2fc4a7e0d251d5f85e4c12260aaf0fb2831542e4e093b0f7d8241c12920df1040e898ba757f0d0905848236c4c3a0df30ba487d2c523e09891a3783152617f085305698276c1bb61fdb06f985fcc121608db05d582b2c3f262b5f0bc9494fe7f4a21a5042987e4c2f260bb3070a839ac7c160bad04d68202c3f5e0c6f06a5824241c121f4d11024a0fe10a627df101fc28cc58dd3fdf8fc985d8c135a0c6e93efc3424135a0c6f0bb187e4c11b60adb0f6d898741be6080b0485821c43e960e6b0ba58947a4dbf375f1837822bc553e30df1f0f83494134a1f2f06ec8e1bc165530df8fa187cbc134a3e1e97afce3bc10a5375f9aaf83494553e2d5e95afc34245a2609891e478da0a5abf3fa51caf4d57e54be2a9f1f0f4e57e1612291f062a85c9c194e093b055d87bec1c2e2ee6952fc2c2410a60c53154f8ea7c5f4a0df304ed82b4c3d66359f045782e942fa60e570bab824ec15761fe70bfd8b67e5d820b9c9acfc342416123bef194f831bc3eda179d0ff3824ec3df6371e9d4fcfe943e952a9f84468ddba653f0d0905848214c18a61f4b04ed82b4c3d6617d30bab82aec2ff6371f84a4820a413121fb10402826ac2fe60a6b066d8d2ba4a3f0989166283822523f0c650fb28e9bc155d3e1f85848ba2412920ae514448a0ba543f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb74b7a4c3754fd014f49840087e7411ea1f7505ea85f54f822173cb5a4c32d415814b49840087b842f0216e0b1a4da3848c120db50626910243e76173b069f833cc2d8a085324889c92412624989238487d2c15960df3048585c2c18d61f9b0fed8224417460da30fa187b64ff220ad2b924c2c241d16178b121b837cc12160d4304ed8396c1b4609c339c482524143a0b9d0ff38205c12760b3b053385e9c53166f89840085ab419be17350bb6837543e1a17f504308308415817389840082bb42f3a1fe7040b824ec16760a67072b85e9ce1120b91056087cd410c22d50a4c4c342416120e1123848262410520949057685e743fce0817049d82cec14ce08070bd39c22418b60a5b072d8202c1416090b06a5825ac2f160e310614824a43fe20e1505d8834943f917089840082e8c1b460d4304e185fd412420975056082184ce1317ed0f8651c261a120b090b848352411920b4904a482874173a1fe7049d8299cf2120e3107458362ca2120b8abc84c2144ec121f9b062d8296ca2130df304058282c18960d4b04b58c20c3fe1760986d18270c2e6a1f0ca304c7d7c10ea16eb04f593a841016090b06c5828ac1c620cc532045b0262d8a1ead16c65d0261c620ac53204c22e414b1440986fd8305c1aae7d5114d852026109a69a0b804c5b1415067f60b004c260c547a348ebff8d4b8410015ff186fd93bc2dfe30a59072c8382412120da105e082e02f7e308e5062a56fc612d26f0106f752fc6158a276eb9f8c7d2412e153f1871d85cec12761f3b0ff3837ec8d214df1867585bac3dd60df304058282c2e360c5b0b6d837747c8a0da2b0f8c35e4fc2141f1854985cf2fde30959246057bc671ce0e7ab778c204c2e794ef1860b91a42ede317ed059655bc61c1209092378c34243f620c7112a25abc613420b80a578c33ccbba269d133d058bc619d616eb2750837cc1016171b04ed8316cb84164f1840085cec15ce0ac106b885f3291e30d09044083204150209e10bf087f841d120c37049b85adc176e0a7704bb85ddc15ee0a01058087c2412f27d70a1b8de44458017d718662935c4dae30cf304fb535c687a21fb737d88f4c43fae0c6911de999c4a2e20cad2f98545c6f7a20ba3062d8202c10560adb072c87af43f2609f6b338d06c4e4e209f733d089dbc11320a58b938c32b4d1620d4325d883a5458020e5705ab922c4127608bb05238311c9d223b3705ac85c6c2e6e0df3061c85f2c19d20e58b7d8c3a2c1b16178b06f98202c1216171b04158396c7d1d4bb18be888ef483625eb1044a916c42e6e465106f985f2c1cb20ce92ba8516c63e8646b1052c8396415d26181335882a64bf8141b195278ecdc9d215eb1b15885cdc3e8666b139e887e6acd63299d06d151ac62f96082b06f98202c2e360c5b362883772c5630d913a58990c419d20e59332885f2ae96308010bd287e9478e232090f9d968c2d163565105d1522c610020d5733e087cec11c21f61160657cc6100241910b9b9ef44174624370fcd8216c18b63d3106f985fcc10161fd715278276c10960d1b061d8352c10560adb063488ef414b20e590674837a43d7a08b704d283644a462643116008395c1aae093b0f9d839ecb463173b0b98822c410c26ce0a918c214cc30209f706c98244c2d5a1f8505698d6743fe16431907882bb42f3a1fe7040b8285c1c2e093b059d822ec15761787072382dec194e08390b989118418a97bd185a182af41cb217cb39e8c37cc918153d1845d82bb46b1143d1ace899b44bba365d105d18e8f418b609bd1f4159746197a0abd1c32839d2b3a3765127685a746a3a21f7d047e8dfc2a3a30da327508316c14ea080b0b7e8b6229da37cd12368959441b4566d18f56827da8da31f7d047e829643f960a2b0bf98242c16d609eb25285f3461bba171b044d8326c1be6080b05058392c139617cb0f55835ac19d61f9b05ed85aac14b20e5905d18368cbaa20818aba8c39341b22093905238391c12760b3b0f7d8395c102e179d3ea8d284417395d5184299f94414ea0e753ca882b4c3f862990bca8c214c1266083304ea839c4140a080905c2833e2fca30aad04ea821d43fea2990bb28de944aca31f9b3328c37cc8ca3171b27485e94617460da30fa18a67294a35c51053a5c94614b20e59064c8a4da84a31f9b26c88e922b8a36d91043a5b14610a60ba306d187d0c11fa0dc312eb5e1463d5a17feac28c5c6c15360df3048585f2c1c162748a028c7c6417017f918bd983852bf23176d0bf682a729f230d090429837741b8608fd052c85f2c10560df304058276c1cd60ad305e285f141c296d918556827529b231f9b062d837cc101609f30415829641cb20e99149b5c6461056269717a4586469d2241918ba187ba47a115e91853a98184636d4e9198d0837741b460899247051a461612084d2d48c2e74183a0a1d344882522a5230b0906ce82bb412923eb1056882bd42e1974918b8d820acd2c1649184878253411bd789196e48bcdab123248f07075a2467ede0c52a448c5f2c10560c2b06f98202c14160aab06d5839ac16967111070a87fc413f208f8ad88c7d2c19964b1186f98202c2f961ff3044d93442fa2316c705e385be43e094d11852c99084aa230a59134b9cb828a23362f0f825e446109a5a40ac88c25a41ad20858a488c2e3447dd711184b282912a2237e6104ed5844612f20cc531085f846101252113708c392c1a960b4b06f98202c1416171b062d87bacf0c14a11858491b8418a55211860a90f82c423501121f097042f8230ab5056057046165e0a09072582d2c2e960df305058242c2e360c2b0f6d8c4d41bb95011a1f08282497020b2ebff0c2c2418a60dfb060b8355c53620b9d0fb6823b4f5c15be1847a87dd4116a0cb50b9e87f54158143e195ab8276c44ea4980b6f0c2c24154e09a7049d87cec3df60c1714d89a786173a0aed1b735c78616120c53048b82c5c12761f3b0ff3837ec1aae29b105ce91b8615da3b56bd70cd1c412915ae18f7485d0c1b794ae18fa182f62e5c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe7049d838ec14ce0ac1046885c32cdf372f9069785cbcc1d216cf257cc5db4d6f172f9b67c983a4b9f20a6f043f9a5e2b9f3176d3dbc5b3e610020b09062982fbc3ffe75590be98395c12ae0d570bab824ec16761f3b055d839ec1a0e173b0bfd82b0411a20c61393c5ede6e6f209ef35bcc26b42fda2750b9bcc20043f3a0c5334bc8298c1cc609ad0bf683a743fce4b41049d838ec3dce55d8b4bcc200416120c530be9995a41cae09570bab9e4441582093b059d82aec11a20c61073d8341c2ff672798b988264440ad62798fce8314cdb72093d069e8290c1c86094306e982f4c11ee0c2f040082c2417fe60e90bdf85db4135a179d3ce487f9c102e1f3b049d82cec2e761efb053385e9c15820bf504c8825242ea2081d0b865b6e610020b09255c820441822173105bd822ec142e0df73074831dc2eda09ad0bce5fae61be6080b0be5833ac113656b9934b8396414b20ddd0fe085bf418e94ab9840082c248e7208c1066087ac413620db1069787e742e5e60e9373485b3c109e176d0bf69f504135a1fe7040b824ec16761ee7048b8339c7e926ef105e651ce610020b0906299c4e43f5a086d0636825bc3dbe0d9d0ff38285c127608bb071d8299c16f60ac1046887cc41cc20b0cb89cc200416120c533a1c82894124a0daf0f8f9a9642ebe0e9f3ea087f9c142e093b045d838ec168e0b7b0560823443e620a610bdc8a39ae87308010fce93f642eaa1f55049f9a964167e28e7056f85b44135a5fd8bfecc36443d855fd9ad1485fb416194fd984009176412825bd90537983a49e315bd985f79f504135a79c9050b87cec117617bb05bd8a39c2da20ae10f985576615820c610b96517661a7249d8bcecc2c242f3a23ef3d145276683b26aa128ecda96451ce0c7ea0ecc20043f3a0c5305919a96451ce0c7f226c9936412760e3b053387b9c1b2e0ac10630839842fda09ad366cc22b43e1a0e730ffe8348ac9b31fe73ea051366100208d1056882b04402e4958b86cc356412920ae50bdc50366191a6e1131788d0341ce94f59840087f9cb6b2093b063089e82f6b30cc30f7a56d6616121fe7050b824ec11761efb05bd85cc41322094905728d992eab30c53057985bcc17de1fff2d2085f4ad2b34f19392c5256616120e3b0b9d824ec3e760e7b05d387f9c1bf6094904c882bb45cae1731070683672d4b37ce1392c5296618564d10b92cd2664ff320e4b04a582d2c1be617f30505827cc2e360dcb061587bac17020e59052c9a5842f420819066a831d2ff330d090484838241ce20871364c98b8417022e9106f98302c14521f8b04e585f2c3f560c6b070d8282c1c2a0e59050d83a9410320d4d0b71833547da5499986849e26412120e0904389b264c5c20b811748837cc1c160a290be5831ac3f36090b070a8396415360ad9065287ba49f220ea2b64cc34241b420cf1052c826245fae17cabc4cc392c16960df30505827cc2e360c2b05c08396414b21ee93a7053c661a1208530600829c415aa09091e1e8392c12960d4b05a5837cc2fe6080b05058322c3e960e2b0f9585dac1836171b04ed8342c3e160b2b04358246c1a360d5b07358316c3dd60c75340c82564b0320ddd260c826243e220d650410838543d7a1fe90752834cc2d994c19868485c2416a248c1073685b8c2d9958198fbe8979ad0330d09042982cd41a9a67e90fbe82b34199a0b510751820cc2e120b6cb3f4c342410a60b3506a6821743efa16fd0566833341d46083305b687b8c199217e91280557a616120c530b6885cc41cf60b7b049d822ec3df60a67072b87b5c142e17ed06ce9dba615da0ced04a485f4c15ca24c91b325aba618a617ed06ce833b4cd8162e9845887cc411a25140ae74c342456ae09db05ed87f6c1be6080b04858392c3fe60acb04849d5a41c1160e9868492da43f2608db0f6d898741be6090b0538821c413e61f4b0ba59c20296d30d090bb18238cd5823ff914928e6b449d232253ab4c29c4aad3087112a2595a618a60e3b069d85cec12760b3b0f9d87f9c1cce0dfb06ab8b004d8d16e6984299e1a4d7921f93304087d8c15a67b4105ed87f6c1be6080b04858392c3fe60acb2b785b1a62fda529106ce833b42fa6092314735e1a611b61edb06f98242c13e6174b38e0581a611da2ec0a034c27cc1c160df3048585f2c15360e59052c837a4c8417ba98bfd88fbc1576175716005cea614ca171911578f73a87534ac93ff85f6a616120c5306fd8305c59821fad043682a728b5308012df087e72b3532fcf3f605a6a614b20c9926305c6a613e60e0b06f98242c2f961f9b054d8fbdc1cb176a9850991ca2ad530c6b073591aa61be6080b2d54c27cc1a96082b37f85caa62eea0bd53154c5cf41bfa4728be54c7efc11b616db0f6d837cc1416090b04f9830ac2e9668a98b569bfc29153177930548207aa153174b37f8582a6766e235715ab98642be5329491d2890ca29e53099105488c802ae530b3b04f391ca62fda4e60bd94c2b1484515b2984e083a8417014b298f9d914a2e6530c1706ab8b00453dd43298684838c47a820a5104c497f245a8277c11731514a61aae4628bc94d472495922c01072b8355c12761f3b055382c5c9e915e298bba82a9c134e093b0f9d8395c8c532c0122045e8a645820b9cad14c299c1cce093b059d87f9c12ae29eea114cae3cf0517c2984ed82f6c1be6080b0be587fcc11362f3734b05e0a61c620d091ea082944bf922f371f5b8b98c5a820988afe4c342411360a9b04058242c19960e0b04c48b50417016bc98b8d8226c15360df304058242c1c960ccb070595bc29b930931071882c441a222f8ea2e4c3a0c1bdd79c98584837ec182e69e10bce5c7266cae0c16a8e4c3134e3c24409256487cec134e4f48a764c5db41baa09ccab64c5fd4b5920ba71c738b002b593179d156885fd29593173b16a187cec1bf60d5725088a6c2b993634937a48337c1a7e16ad11695932615b208c3040c85e6c10160bcaa464c2c9417f208c3072c8bebc17357f4986ea97d262e6a) (ReplayFast.packedGroup 6 0x7ae52812530d616f25024ba1ac7e54ecaa2c00b21ac2004161241d527aa8230419820cb10f58826c41b621f8904248393c185e0d2f042094f542ee61f150fca82bcc2de60979350254f562e5e0cf330ea825e43f3a60e90b679cca42eda17ed0f9d82b9c1bce0b1706e68fd24106a173cb0eac25e4cec941d5840082c2410220c1105088312414920a370f5b823dc3dee4a452e6a831e416f2429515ab8a39c1bed5cd5862985cc41cf60b7b049d822ec14ce0e57050b8f79412f27ac1060e83674852a176d15ab987941bed4f5584bc95d52eeab6aa53cec55d56b6aa1ecf04cf91b142efd5b5586848214caaaa0bc50be287f14104a0c4f0444832241aa617533cb255556a52a17730f8a87e5415e616f328aa8eeb4165d5155b52a9ee52c2ab1fe7050b824ec11760e3b05bd8ffbaecab0e570bab824ec15760e7b0bfd96b92d4ab0801058487e7418a60b550baa87d543e3e083f049f87f742fa60e5704ab85d5c12760b3b055d82e9c1d2e0e670bfd95e5415da1f1d04a482b44161957958591827d4ffb21ef4bdcac2c2418a65ac50baf87ffc17de0bff367c85f4c15223908b6cac200416120c530be98395c12ae1757049d82cec15761ffb068385fecad2a7a45046883184948a0da9133c55a5610020b09054882884948a1fc9150052a5616960a2b37f854a56b3ca56e5224a50a5613b60bdb06f98202c2f960ceb044d95ae45e9144958baf92f94ceca6094b44ac29641cb22fa1044c9c592c12b4c452e8a82c54192a56c53e8a8ba043fce0817049d82cec100e2db72e7082ec41c1208f111d28d992fa2b7259063f5745617fe08012f0a827bc1882094122949eea4f3b21f3b050b85eec11760b7b057096b92fc2b17a5041c57856d5ca1fff3cec87f9cf5ca093b2b62947642e9a2db717a48202cb9c2092b0655839ac17b60e0904789205417026c99055083524dc8a0c651b32520561a1209f305f9837cc2fe61f8b0be58292c14b20e5917d085c6411321ef12a3085c2412e14be5840087e742eaa1f55041f824fcceca4f8505849eea4b4520949056882874161959e586799db92d3cb17f5063e8ae22e3cb1771061a85f32c3cb60e931c2507963fce0a17049d822ec16f665c4bb72d6b14adcb0d09055885ac4c4217ae58b689b092b5cb390d05845ab961612480931749268415da0e7b050e89822b9cb08db0b6d837cc1416171b06159a9141bb978e5a4728382c524a3736a472c27cc1c160df3048587e6c11b60a9b0bc987e4cb50208bd184259d961a12085330b282f142f8a1fc5041282adc189e16af068f85e7c14be088906448354c2ea6089f3cb2c2d7c19e635971f76897d2e2cb16e90f7488a02c2cb726504b4835a416d2178f0f57839bc2ede1f6f057785bbc63de0def067996fc2e4cb08533bd28237419ba0b770be7831741aba095305a9837fc88cb0cf311cb87e6c10b60c5b06f985fcc101609f305ad8356c1a960adb188b5de961a126025044082a0417c217e10ff0830dc126e16b705db829dc2eee0cf7057b91a9416f22a4f3f528396414b21ee9044c837741136080b05ed8ad5ca0497ea58be587f2c1be617f3246082cac194a4ae0a352db5c4d04a50253552c2c242da26c252252824ec3df60a67072b87b5c884a0d9d050e899e4abd144a5840082c241cf60ba70fab85cc41522099106c89e9141cc20a6129928255c16ae1757059d822ec15761747062385fece1b15325858487e7418a6462506ce83074143a17d304a4827ec1bf60bfb059d87cec11761747058b8311c1ab21fb90bdc828341c4609150b9e8eb24f6b14625862985c7419da0af50be982c342dca092305b3821e415761f46b612c285c9eb208bb054882dec2e61442585848314c2e3a76e8b412d2d04f2226ae92812ca39c13ed6025bee285b74145e17ff37e2c342419e66a61046d87b6c4c3a0df30485827cc3e96174b0704826b4ead21fbebee2dc714119e6dc5a362826fa9b8b173106109e912ab8b0ae50691597163e6208b10548826441002402105845c716838a754504d682b3a838b6ec504d69ab1419bd6ec5a362826b4da8a0c7eab62c30042d824584a362c33ccb5897ac58615942a2b58b0d3914735ab161a12085336a28395412aa0d01072e834fc18ea0cf33804833ac2dd61eeb04f58323457ce0df304058282c12161f4b04ed839ac169616db051585e4c3f260909070482b8c2ec6087105698262413666b810751993241cb16d45ae74983a4d2b17545868482604156216b105979484410120e4b0ba592e041be6090b0b8d979163db63cc8b722c214c1c2a08a5055282564539d464592db82b22f48b2fe70400569162f320944b522c3a6414b14a458fca8b004bde21730b122c5cd416594245bff895ca41a755c458f9a8360c3ee94c4595ab9d11613b60bdb06f98202c1c9617cb0ff99bfc2908b173505865c1162eda179d0ff38305c12761f3b071d9d6129f0b099119f85de161b060b74abc2dffc4f2216785853889874870a1f93047185d8c1bba6ac11cd658e16cb0a0c7ea1c2ce85c2e357d858bd69102495921f3b3ac2dffc4ab0b09a737a45961619e628e6a2c2c36d4e30a2b5704ed9fae417b57185a04282de42ef240d914738342410a6081f0b748b6dc46ae0e591c4785f2c3f960a2b06f985fcc12162f9b070487cac2ed60b2b04f585ec43d8217c11700831d413120ad3059a830a411322100a042c200416121f9d0629989e43e2a0b95057985bccd40a0e2504db8253c1b5e1f1f06af85d7cc1d20e9f0bb6826b42fda0e9d0ff38285c127608bb071d87f1c14ce1ee7042b82dec158208d10f5a87c343e620c61053083914115a5a058ffe83a4ad40b080105848314cc80a7005040883044149208f70f7b85cc4bde217d2b202c7b7c107e093f059f983a495f20adeb802c200416120c5336fc99be43f5a086d06368273c12de177f3074836fc135a0e9d0ff3824ec1c760a670560823443d6a0b0cb6fcc20043f3a0c53069e8390c12860c2f05ff983a42f7e176d04d685fb41d3a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff06ff82d7c198a4f0cbc76dc3b4158a6f6d363a9a982e1db23970fcd8316c1be6080b056296aa2dedb4b4906848214c158a5b6d05e285f14ac995b6dbc728ccc410024d6d056085b0412420b8137ba92e34be914d6d8400831841cc26b8cb2b6d9e141702758d3146565b6e2da090f2b3a9bf32e2db7e6d05c782fdc9d5a7910bf36c25e4acda09af0f779c6d417dd566da0369f1b4a4da6a6d30368263ad4db56753ff8931b4137d526d8547959d4ffe216bebe36c223cacea7ff1065f531b6c0da56753ff88227c158a28e73c7299a34a9ea4af52bd68287ac0db0c0f38da501b69b5a6fad3aac8263adf5b16c53c888303cb58957ad8fce9b1d41c126ff10bc987e4c11e217cb0509837cc168a09db05cc97584ad694dadbc8882a3aeb5b085328d687e8c10c60a2f0bff8264ca4ea0a79363a546b61a125cad055885ac4151217cf308853ab617ee56753ff88233acd5b70cd0b629b024c15a6e2d1e668368c17460df326f885c6cde415cad842997cb43f06084306ff82a8c3f360c5b06f98202c13e60d4b0415902b2c15b16c53ba6502b62d8a097937f857cb612f2612d2c969ecb4121e567532489bf32f65b532d05f78b944158a4bf1246654cb6ca5a5d2d3ff89e4b4131d5d2daa96961d4131e0ac52578554b6f25a09beb296de4b4f222098ebc96c5b14b199592d84d782c7c181e56752bc28227ac25b0cc52aa6504b6f7ea694cbf16c3134bc515e2d861187ae2dc5b0e8b0675839d4a59a0a74b316c31acb6ea0e6abd16d0b341702082b05158202c12160d8b04f58f0baf85b08530fc18210c2f9e088f04d18316c1cb6080b048585bac2f1679a1073a540b619e67720b016c2d348e5245a906fe91e82df9b08010fce82c8c16aa17550fee828f4ef0a08deb5e6c3424164a0ae9072c8e23c10560989040585d9473cd4dcd8b8c885daeb9b17353384557362e320a590be5820ac1be6080b071587cac1cd6095939d45073613b64b1105ed57b3617b6080b38c853b3611b60cdb056d837cc2fe6080b05cd8362c18b64dc9226654b3612625b8d071850b361cb20a592a668362c101616eb2f485533612625b2907185133611860ba2bc66d5aa48a9958cdbc7289dbc919b668d37f85c33613e60e0b06f98242c19d61f9b054d9e1829e9b0da904a45dd3618b60e5b04058242c1a96178b26a65ad3618d60e6b04b5837cc10160a0b04f98352c17164d4d8704999341211554dab54908a48a9b0d09042985f14709d694db6268342410a60bc50be28313c181e0d7905af833cc2d8a564dab5483852cc9b0931071887b045d0d5a4d867587bac13d60df305058242c13e64a94be26c2004144262b4b626d21342f9e0a2f05fb835e4198a56e4bc26c3a34c3e1584d8b6299a341811484d86628214cef1a1fa3043182a3c1af26c7505c985ffaef1b6d8d0447835e4a0ea7fb511cb56e361b826af0b5c6c2d34ede14b8d8fce8284c1bfa17930b9e87cf4b9c95d8d8f9d90232db1b0979378695a32eb1b171b044d82a6c870a0df304058242c1d160e4b06658382c1c120b810684833c4dc1a0988bb46d04341055568da3628263acd1b0e4b0ba592e041be6090b0f6d87e4cfb025e80b146db2342e964b81048597912d91b0d0904848382410e20cf104c487d2c1be608db132e85e4c1bba177d12745023616120dfb060b96a42de1b4c452786c34245b6e5ce10704994345e92585104058fadc11160d8b2a86920549332087104c48224418520830aa86db834bfe9650d868482f043d8217b1072c8e23c1312082b06149043610160d8b04185783612660e14b706c3424169217b11743820c2cc1b08010520835048a526a0d8f9d85eec134e0ce13806588361a120e8b0725824c41c620909070482d243d820aa106148ba42b01b0a8d04a88a5241c61700d840087e7416aa17550bba8237abfeb6c9905c05bfd63e0a20d706b182ec44c2d67f5867092ca42f757bf58be8959d49bea0b8f04d7823bc3dde0cc504bc93114b58a0beea6fac3424d3ea0a890be7828bc198a09792b725a7d610021f9d38ba933d416aa17550fee828f4c92208df059197fc43e7609a7054b9de12b5eb171b04159344295eb4db526885cbd62f3a0b9d0fb68e95a85eb0a59072c8326415325460a67ac331412f240f4aa7ac5c6c1be60e4b0be59bfc2b1eb7ae53baa5a3d6aeea098ca47ac7e6c18b60df304059cdd281eb5f75044f9b712beeb094d27ba5bdd6169a4728a7bad8dd4a7e27ff0abbac5facb6ea1feaa3bac7e6c18b65b7586f98202c13e673758b8d820ac716d63758fce94fc4bfe21f3b04d387d9c1bce0b1722d491e841bfa47293ec282d3292eb0d4b37f85c5d610a61fa304319f9d282eb58813ff85f9d612f217ff067985b14d8ea0992ab3ac214c1b6a58750fd1833dc145e7274a53ac39348a5172758662989d2a4eb16c50bff589d612f217ff067987e4cd8eb08db0b6d87b6c1be60a0b0485827ccf589587584299bed419a60979203a541d63f3646a9062d501d6bf6a7fb58679837fabf6b0cc513c25bed6896a0dcf06cf825e49d6967b5844c87c641bba7165155e85c6a976b6ac112745ced63f2617932b5a96a04117a0ad304d983a8a9b6b17cb0615837cc141616db0fc985e4c1a2609132f405c6d62d8a5ac4a8dac5f4c2e7a1eed05f18c15abd6b6481375ac24742fa54eb5869c83314f96956b5842985f2c10560df3040585c6c18b65a8134a083772c56b0e21074250ad658320e14be5ad96142dfd5cb5848e82dcad96b0d1d06d4532d616121fa905d482522c96b1fd30569512d618d2084d2b9a562d616120e570bab824ec15761fe70bfd82e74c0d2179cb79ac2c241af60dfb262055cd6198a7334b39ac33b41b3a4fc1142b56cd610020c61053082d12e66b0d09321a8220413c217e10ff083a24186e09370b5b82edc14ee1777057b923c412f2563530b283274113a1f15074a82bcc2de66d953a1a558d6f46a17732d62827daf46b79d93e1a82f9456ae08a306ed85fcc115609b8be1ad30d483ca) (ReplayFast.packedGroup 6 0x57438746940b2ce8716c5307451d0e192608acbda1c7c941c295b439e1b8a9241d154b43a74187edae68709db05ed837cc101617cb20415750e1af22448b6a1c5c6c15360df3048585f2c1c167250bca1ccc0414b22fa1044c95182e2870b81044883a841061414384309320afc873301052c87ba42dd24ce0bb21c2244106156438634905d2cc870d7926a65190e10020c610bf85690e129a41752c4e5290e3f3a1ef5068682ef413fa173cbe21c2a0cfe055c4386a5820ac1cb24d1105e087bc43fe14443867982a0ccd59584386628260ca0860cad214e5410eb49a620d073a837cc595a09f33d1653e0e65922d48bbc1c260c5a915783849d85fb42eda7b838ff382a72b707092305b95ae0ebf220e9ea5c1c21fc9d926503047358e0e10021f9d05aa85d543dbe083f3f168237aab07085305928385416ca0a65056991e043e861f631b528281283070dd1365a5fa0e3efe0cff06e78c8da9d0709832e415da0e2fda0b8d13a859a0e9d9a6a60a341c20042f4a0da53110834643e4217cca941d12d4191d6283a25a8283a85070c4d166b82dd2b9070b77067b923c2990708010fce8314c16460c6107309b362b10709db05ed837cc101617cb0ff99020e113638b6bf81c7ab4b0e95f038fce8314c2f460a6307318258c1c5e16ef072f828fc2fba0c3d368187afc130656750f5687ffada075cfd30be9140c154e6503849d97bf28a070b0932fe9600c1b124a033cbe831e4162a099505bc833148c06093b0ff385e74c9fa1ffea301c33ec1d0e1fc72d2285fc29407080105b087dd492fa0b23063c87ffc1b0616c53c7e82a5c10fe1f3b047694182b0070b0905919bbf4dffa0ca905ce8305cfffb1f3b054b8360adffb08010584825243df60dfb049d87cec1cf61fe70b9d82e742f3a4dfd05b0825842eea16f50698537f610020ac10716905f2cbfb0b090fca97bf412760e7b0f98822c41152099104a495ca413f55efd8f7391ca2ddfb0801047a87dd416c25afd049d87f9cbcf95afd840082c241c761efb056082524a2fa0b2112c4573f6d1fa1f950bf682e745e62172cb27ec23b410fe78fd8679963f62d5a5ac4b47edfdf41c76093b073d822c413222f96bfbede5f43e2a3b6533be8269c3e766f34b3bec2004c6fa0ac11757835ec3e760a97059197112c6fb0c91045882dec11760a17057685f5442ae0e9d060685dd2f2fb24812cbec7cec1bce4728a4bec995ca7a20b7aa8bed60841611617d874187ffa82fb17d50bba5f9f61b0608f4af3ec38b417396e7d845f836b4177d767d84c485ec43fe1667d8f568263a8cfb627d1ba88233ab4fb0a6533168214c913a09133830589f6c53a4fbd3a3e991f41bfe1ead065f5d1f616be1ead044f591f6f13a17ed203e826fc1a1e16ad3d9485cfc111a2330a03ec7ab4155a0c7f05c688cc29f7b55dd065f8227c137e16ad0b9f90ef4f6520d0f305485fbc2ef275a0a1dec3424111a7fe12c4087cec13760de7058b937742eda179d0bf6962d43fce093b0f6b91dd4cc5a6b3d344a88d5c2f961fcb0615837cc2fe60a0b0fa582aac2e3616cb04d58346c1ab616db2b9e8287ca47a70bd063283854114a0ca504c483944fc8170bd8fce91f743e7a2f790ba185cf41b260ea305499fe82ae7b0a650b8c83854114a0b25137b5acf6a67a0a1f20e695732a67b0853062982614b07a17cb0fe5837cc2fe609f30fa5838ac3e5616cb04ac948f4543e1fd30be98324c19ca0b7304e183a8c2d721eb90499838cc1aca1fd10528953845bc20b80a91ec20043f3a0899176791a742d821f3d056085cf417e21eb50549822b2b07b0801072c82964e93a0b191767837cc2d8209c1074582b0410620bf10f5a912728fbb0c5306ee98f741d4609c327c887f4cdb4163dd842987d0c15a60e1321e0932729bbb57750ffa82632abbb1f9d042987ab4155a0dff05af831fcff3a088d074682ed4ffc2098f0f9d85fb4fa8275a138f08225c152e1fe7058a85de41276081f23ba88d5cd12a17cb0415837cc10160e2b07359b974123e4f5d21ae87cf42e86173d075182a4c13860823325a992029ebb1f9d059182c64cf6a1f3d0ba182e0c2e7a0ea30b5a82a4c13860e02a1aec29642f96082b234e837cc101617c3071587cac13360b5b04ed839ac1d461efd372e85c4c16ca42b51f575b97610a6171905328385494ba0ad3150f8208c58320ea2a52ecf404194a3b0ea92ed0174e3524c5d3f4e829644d2e4050a62ec214c8d3a0ddd052c85c6c1be60c6b0fcd82e8c1b46299d0f9c9783280bb17c33cce5fe76fd3a0e59052c96674e352799d3ace837742e361f1b06f985fcc1ad60ceb0fb597674db3a0874aecec7f0413a96d9d8bd08308c1669759d855e826f417d231b730045e6768eea0da2accec23f42dfa0e9928d093a8410ea1fc105c05fa762f9635c904155ba7613e651a11dfb837cc11fa230ca34ec5f2c10560df3040585c6c18b6239706ee58a76f0a216bea14ecf8846d222530ae4ec2f043fe16c9d8709932761bc60d92ba4ec27cc2e3638b6b24ec7c4c1b25449d842885d82f13b1f9521b8562762f1a611cb44ed0474fa39489d8429901a4d35217cb0415830ac1be6080b050585c6c1cd60c5b0b6d8364c3ec60ce3056993e4412ca0ea3246483852fa3b58810fce85fb4173a1fe7060b824ec3e7617670f738245c134e602cb88ec2964a99a0e58b08ede874823b661d16008395c12760aa737a45d8761baa59a8ab0ec7b441291661dbff0918763e765584bd0ec7e742e6a7e2d22949e4a43f7a1f3b0fb38379c162e0b4d3154530761a12412d0bb987c541d2a0b950fca8b0044b360e5704ab8355c12760b3b0f9d836ec154e0c9704138279c2e761f67058b9d6b4111a596d0be8835e41d1a51ed2976917b42ffe0dff05af997b6198a6f0ca2f6c2b14e3da16bf35309bd24f95171edbc6696b12a3db08010fce9bf3495da1f69047482e3c135e08ef0f7782fbc158a6ff53734832ba95db0d09267694bb6156216b1054485f3c145e584d0597533b6f1da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff30bbf96272dfe70e8339f953fce2d5a77c10b8d837cc1c96090905389d632d7e70cf32c3152fce1d060bfeb9f9c2c2418a642f30fd6821b418da0a770f67839bc12de099f0b6f87b7c1cfe0d7f30f99c7ce1d3a0855054e587ce3fce0817060b824ec16761f3b05338245c2f4e09a704bc82b1494260dbf06ea85cd494860b74a179d03cc14aa09dd0ba785ebc1a3e171f05ef830fcd1e655e338795a3cec23a0c693879c25e41c1e60f385629d48a81e7547307348363c2f1e16af0f5782ebc15de5fe33db9d578c3fee0d790b62939cc959245290f9d85eec11f616fb04d387d9c15ce0de7058b96b142d5a0c6f06ea82004fe9217ed29d19828c18c252e30670539ce10aa2cc13ed487bec3e76093b0fb38379c3fce591106158282c2db65f9105a6831bc2d5a76a90bc9551ce1a120853235983714178a17c5055b8313c1c9e09af058f85e7c14be088906449c6ccabc60c0f06bc85b141c2a0c6b0535839ac12d60df30bf98202c141609f3062585c6c3e16082b05c59f90c14b2714306009710ae36716c52c4e82154fb521f3b04bc8269c1c2a56a937a485ab4153d46b3840087e748e660b550baa82edc169e1f4f0f8f87f7c1c7e0a4106a087f74147a48b331c19c03410aa36573ed4522ce2d8a0979250982b7c2eda7733042a831a49c267da8bb99c2c8c8a527ffd214151cce158a7b33a119833dc145e092f0f778257cd4c208db0b6d87b6c1be60a0b0485827cc1856174b2f199627410aa7da90f9d825e4134e68a937a487efabc6755e30547835e4f4664c1d0b569b78c3f7d7a33842a8b3043df6093b0ff397e44d1521fbea119c200416121f9d06299224c184a0a250712824942d6e0a4f04a7836bc10be0b890b6987b4cada6085506ca85e5418d20a0f06bc9618c1d3e176d06ea9ae0c2fda17350ff38205c182e093b059d87cec168e0a670f738365c1b8e0ce70fcb85eec134e6f4905ba97e4c19c20a21071085f342e0a7960ab69c25e4af260a0f3e699b64cd5a7176d06ea85fb42e6a0e9d38e485dd2f9a764d304d387cec182e586310e083a7ac9a708010fce9794cb0c61f9504ca83a7cd706176d06ea87f9c102e0c170bf685cd412760b3b0f9d82dd43f8e0a6706e385e9c19ce1f970bdd9654c19c20c210510838842fea17cd0b8282ef418255953840087e7410c20a61063087c341c8a09fd29405794e10021f9d2c3183a7c2eda0dd50bf685cd41d3a0b750ff38205c12760b3b071d82d1c14ce1ee706cb8391c2f4e0ce704cb97e4c15820c210510838842fea17cd041c82ef457115f9384008218414c217b9264155e4ee7267ff1071d9284c12760e9f0ff388702e72763930fca9f64ac7275d9305ca9f64ee08a6d92aec9d364cdb274a13074f5364e3f3a176d06ea98a4c852608f50bba82ef410fa17bd2349824ec1cf6177b04e38239c82c21f050be682a443ee14693871d9ca4c685e6155060683a72e5276b49040054a4e8eea0ea2b149d524c85270aa704d3824ec3e760e3b06bd8ffbaa9271f9d05918af3c11ea173d24a08360a91270979040087e7416465a13049b82e3c3f1e08ef062082504107a0e3d2b09829bc2eda0dd52a899f44c10aa6d133ed45f44e164645293689c7cec134e0a973f3e5544e164651130634929d43e760a9706c185cd485055113b3fa8215459821efb049d85fb4f7054e138f9d85eec19c15613a30985ab49839461386349618c101d5a13a6f19d78cbfc54a138b5699a34f1ca6012b109c3424cf0a09092ab483822d8271f4b0665837cc10161f9b046d8226c2f261f93047196a04976a0ddcb009d53d4cf0a6c8d05c057f8ec23a085516609f6a43df61f3b049d85cec134e1f6706f382c5c3fce5f912ef193d22fbc76f492ef1c2d34c0c56de386ea9c78a9bc765e33af1c32c4ae4555e3863490ea2cbc762e306ea9c78c10aa2cc12bc187beae3c70801399492b243e7608fb0b7d8269c3ece0ae706f382c5cfe9253a30bf69828c18c20ac12971c3084e54562e3840082c243f3a0c532eb19cca4f7524ac90f9d8269c3ece0de7058b8295c2fda173505a692a8c1a5a0c6105608248418420b7506fe85cf4177a56c90576825241be208a9074982bcc1ce645a2aeb1c21542f522cc13ed487bec2ff61f3b049d82aec2df609a70fb38379c162e1fe70bab9418abcc7080105848204414221f810720831dcb8c65a638bb68375413ea17a7059d83a9cde9142638533824ec174d5c63ac31831dc2eda0dd504fa85e9c16760bbb06705618e2d5a78e532b65218eb45217ed24225418e169a7fa2b031c7e742e6a72a8bfd1c7e7418a64aa30bf685cd48e520a9d067685f4c11260c930b9e9190cbb4153a384008288415821f3506308218495460dd50bb69e68cfe9145a3ad1487c32f3470b090fce8314c2fda32173b418dff446525a292c5a82ef42fea1f0d06e4839cc3ee27fc30be982454ce694aa38bf69dc8ae5471f9d0629910842eda33311609962d4145a179d2b6485ef43fce0cb30b9e824ec2fa609fd226199202c1471f9d3b919fd24582617352791c5ef46ff9772385a698912ae470801058487ac413620db138da832b42d5a16cf06ea85db42fda173506e68b66416597523852a8395412aa0db70bdb8353c2e9e17af0b8f85b7c13be17df051f834043e020e5d0bae9b08c10aa2cc10f7d824ec3fce7c2305d683134bf2258fd066f5f08e3ebe1ead2fa15b08ea0461f5f2c48821d42dd609eb27508202c12160d8b05159d022a0470db52d62832b4cf857fc38584826743fce093b0f7d8241c9e9967c38b568337c1a724bc30bc68ccc297870801058487e74e186088d204696204823a1f3b38f09b7841baa176d3cec85fb42e6a5a2906f39fd243fce0817049d82cec10f60d970bd39290ca586173d1bfe827f418c21f0d045482f42a58708010fce82ef42f7a6f890bfa8b04c121a0d21264182b0289870c53067287b9412e64643190b5c30e6cc66de12e645830e10025b353fa1df13415815f43ac489fd82de870d090b8483144ec85) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8d332159cee10a6753b05bb85f3c18ba0d5d04a982d4c2d8a1ead311d911941af2088ea69dc27b46fb9753b8b6287ab4c476513b06bc83a3496866e1124c09110aa2770bf70feb87c3c2e1e0a0f0747820dc181e0c8f0bfb825e4f87609ad05c6930745982568131ad588ee2fa27c42a11dc7f8c47117c3bb41d99a34f1ca73db3c1d82c3c3fae6c1331095e0ee1d1a4b4328165a0ee156e0c4f22a68303c1d1a6b4ca01dc2c2418a61f6d04768f39a9fb717313bedc314c1cf60b7b049d822ec1cae0a17397a52f6e2fa244b4b9edc3424156216b13c2682fdafbb70c692c218263adbb7080105848374413a248dab2edda25446ae17cb0fe5837cc2fe6171b059583a6c1ab666db065282c9413c65ae133da90d72cdb70853070a82d9415a61f4307518b3dc634152db8429923d4cc5a0ba306d1896042f8678db16c0824cc8d3a2d52bc6dc214c15a65ecd3b305236e1582431b04a45436eeeb608bf27ad87c3cacea1ead0b7f53d6e1d1a7e82bbadc31a459821efb049d87f9caab6635b06879afccdab6173eb1addd56cccfa674305879b56e2eda17ed38f95d56e3d5a5742aaadc26fcef06098ea2adc5bfcf2b76dcb234d821542e2a0a953de587c3c1d06173535f991c2c177e0aa707538375412760b3b071d87aec3df60cc70fe387b9c122e0e570f6b8339c11ae08010584998b48eea519b04c29752cb07a419b2da585f2c3f96082b061582fc4e056094906f985fcc10160a0b056083524bcc209f30fa582aac2e3609db0f8585b2c13560d1b06ad8362c2db616c114e0830b4170270bd37a15466e1c3e588322855066e16125d4b06a296d2c15f20949375599a6e2d925860a34dc3a0cf9d61f95058a83254efd61ff50b9a9284c177e0dd50bba82a9c1d4e09a7049d82cec3e760e3b0f5d87bec120e0a670f738245c10ae0e570f6b8201c2f4e08c724f585f4410020b09308d9746c1582431b20c182522863709ed06b891982ba370b093555827441292176106a482c641b320e1f2d889872c53820e65137b5846e10020b090fce8314c16461f7923ba85d64883616c105609aaac129209ed3430837242fea0d43056185b0c1d46173d0be98270c11265cb4a20dc214c18a62f490405824ac19560bdb04ac957341c3e2ecf2dd58fabcaf4177eb847887fd42e6a4a1305df837542eea0aa70753824ec16760e3b0f7d8299c3dce0857072b85aec100e0c87067387e5cfdd649eb8f8785de43fde61ebabba82634c1517eebb375949ac1c3e61cb20e691e2c183d66eb85d89c0ac3fe20e1f072582d2ce5d70df30505827cc2e364a58be75c2004df964a130f8782efc1baa470b0b9a82a9c1d4e09a7049d82cec3e760e3b0f5d833ec3df609070bc38331c3f8e0a670f738245c1b2e0857072b87b5c2d761f7b04038321c1c8e0dc70bd38339c3f2e08a72e559a1aca4d60e1f0b7c90734b4fa0c1f2735827c4158216c1183b539ae10020b0904a485fc4b0c20da50bc08204c94d71705343083862a4d70801058487e7417e20df10560825241722586104f6822843f920d7d23415a1ae16120c5321d58307cf8525a7d070f96eac2fa61eed33a585f3412920ab30b999efc2b757091d23a15aeae1a3a08e506d4839141ba21798a1d5c200416121f9d06299baacb0c217cd04a487bb41a3a6aab0be9822b415820893064985cf42df20a1906425baae3f3a0c530ff18204c2fa6173d048e8224c11596aab868e87b441b5208ad1f64823943dca0e92ae55c200416120c53059193cac183e177105b882b0412920d1d04f887b44115a3ec90f86836a41ce655c4a795c2c243f3a1ef93e149952cb4fa0af9070f9c0aca4560b593316960f42f961fcb06f985fcc155609ab061d9560c3fde7e2b0fb882f241b927e150bfa839f412317e2b840082c243f3a0d2106b88e73c61920949074a824542e7a0d1d387098802a45708010fce8314c3eca0d45072282a4c19260d990b9e85f4c15821eed0661834842fe9702b840082c2417e20df10560835c412916fcba50982efcec960e3b049d839ecc5d17bcba65a87bec1bf6093b0f9d82a9c2e760b1727a48240ce3956dcb84ca83654172a089504bc9fb2c1c76093b055383a0ce3976f49250982efac3977c292d3e5072ef852489cbf65c3a0c94260bbf06ea9592c1c3e1ec5060f82c2410a60c533b2587c3c8e167c29055383a9c2e6a093b059d87bec3dce0917072b85e9c11ae654b2ea59f52cb696094904f699d2c2fa61eb3056987c94cc5a0e14b3a5c214c3fa64b4b056956d2e1be20d1d045652d2e1a926bcd0ff785b0c2f2217f4bea5c2794f2955d4b8fce8314c15260c9328da5552e3dda16b2b2a5c7d2cdac20ccabca5c214ccc5a794305b285f2c3f960ad306f985fcc3ec60aab04d597d02ec97461d20455592e10021f9d04c29e22c138a1ef9342587c3c81161f3b0b6382f1c134e16f9047a85dd4a92617bd043e82a142ee26b48b425d07342e6a470b055383a9c12760b3b0f7d8299c3dce0857072b8339c8f170a65040082c2418a6698b22c585f4c3dda1fe30be69c79416e20ac104a48347413e208aca2c5c2474115a08f126e65a62e10a60c533d4587acc1ce6091d056987c3410a255cd13fb832941a22380f04185ea2e10020b090fce8314c2fa60e930f7687f8c3ffa09cd0be69c794105a0b710560958743e19788b84938349c3e7608bb20458369c8e161f0ea045c35ec1bf64f0aaf85dbd0c17016f0b848e96e0a9e170801058487cc49e524160a385d618cde920bbead85c31c43f620b8104c4832641cca244f04fc83852ba17080106a2825141ac21798aa85d98b4ae79650bac418ad5a8a17573d2ae65e42e9216700b069f9c42a9217700b06f75c42e1612520b07249a82a82170b1123225f82e16961ff10b7882bc41702098904f485c941c2a0d8504025a82e2ebe0cf30741951caa417600b24059f6a43e76173b04d387d9c1bce0b1727a48240cd016177f3ef15a02e19e673f2a405d402ce0170cf337f95402e2efe689cb005c5dcc10aa) (ReplayFast.packedGroup 6 0x431b06705715e1a120c65070a87c94164a17253ca1826242f960e5106f9838acfde15057840987f8cb32e091533cb9be5e1c3e457b28cd5de5e16ea09fd06c159e5e1a120c531d73833941a920b7104f685f4cd6f60989072b8394412761ffb343087f243fde0e113b469a252b32f0801058487e7416466b17072b8255c1aae1757049d82cec3e760abb0ffd8221c138e0aa7064b82bec104e0e6704f385cec2d8e17fb05ba8360c13fa17fd2b8b9a25cb66a5b4b246d5a25e161216f92f8b8347412920b71218d929aabe2f0b090f86822b411524642ab8bc2694120a1fef04a29542c1c3d6b17840082c243f3a0c530be982474b42e173d27938288c3dae09d706eb82f5c12760b3b0f9d822ec3ff60d3b04fd8379c14f60d67045687c3418c208a905e8825241b4a6ddaad0bc2c8c122e0d17049d82cec154e0c9704eb82dd463120d82a60bc7e7418a60b230b8a82a541b2a179521738245c1a2e0b170b8b87c5c12760b3b0f9d822ec1576170704e382a9c11ce0c970fab8209c1cce09e704eb8355c3d8e0cbb05ba9fb9c2f7a0d8306fe827f42ffa71e70ff1972d42fa571e7860f82be4c3960945070f5fb9e16121f9d062982c8cccce54c70534837f43e52172906c187c34177a0e732aa585f4a85cf0b0906299ac9c3e760dfb0f8387e9c12ce0d57066b8375cfd4e7c6729b38307cf85261cb070f9cd9c12921ec904e499d2c2fea17d306a18247416e609c329495cd9ef94e0b08a9b3c2c243f3a73a723339999c14d21f29059487c34115a1ee704f385f9c12760b3b055d8271c154e0d3b05638289cc1860b750b7c827f48a216667b34d82c228ccf08e70b73824ec15760e3b066387f1c3dce17c72fa35f19e1a120b0904298314c14265d4b070f90734b62261cb060f9669ce74e1f0d068e82474129217d306a4827243fa6423b04c482b4c3fde0e65057892244d12973a7840082c2410c2172904a485b24b0c208e70b73824ec15760e3b0be39fd0ab34f1f9d0629839cc3ffa17d30b9e87bb450ad7ea786b19ea9c14265d4b06c98387c11b672eb0b6d5ea9e16124f27060f9f0a4c3960e1f3c53829a4f94f0b292da58279c2fce0b3b055d82b1c144e33c2bc53c2c243f3a0c530f6482724ce9617f50be9831f4123a38490b9e53c9e3f3a0c53040987f8c2e7a17d3048e8e122d64f08010fce8314c2e7608fb0b7d82a1c2d8e0bc706138269c15ce0de705ba90d1ca98e0d630bde85cf416fa17fd04fe9731c3fc676c704c282514b6965b3505a283414158208f10b6083084884e17d3048e8c62417ae08bb053d8359ca84f1f0d069c82f42884f0b09072b8255c12760b3b0b8382e9c1d2e0e6705348352413925e610bfa830b457121f0d0bac82144d38e0df304f982c2c2ed671c705c0834d41b261fa1066d82b6c2fe6080b0f858362ce28569c78b8583a2cec8571c786848214c3e961ecb05ad826243e26176512075db1e100216f9070f90734858e1f2d0f6685c141c420e190bac95732858f0b0905949190ab98f0c1f36009f0a4b4fa0e1eaa63c200416125f47060f9f0a4b4fa0e1f2da596cd415820a212c309cd1abe8f080105849f134c1860ac10b7c83184110a08ad0b6483474e68f0a6904a48ca042e0d4347840082c243f3a0a1306fe85cf42f7a087d05de9291c183e0e853e269f4442d920ac124c38252410c21f29232382cec12ae08d72ea55191e1cce0b97069c9320ad48f7f2107515291e16121ef920e59952c15f20e1f06499f61c1cae0957049d82cec2e0e0a4705d38399cc70e0a6d04f6829a410521f29059485ca453820e45058687ec42e4a0b19057a8296412721fcb208587fbac70f08012cc385f32fb0f080106299752c2fa60ad70f76822ec2f9a08672cc3c2884e37617f4a4c3c7bec2ff6093b055d87d5c2eae5d4aaf43d23ecdd0f422904469fc1c58020af304ab8355c2eae0b3b0f9d82aec1cce09e7062b87d9c2ff60b090fce9da0c2fda17350bb682bb4169a0949059691ca411520df12d0287c32fe0f080106299741c598217a93ed487bec2ff61f3b049d82aec2df61f6706f387f9c2eae72fb2cdd5741e811a58810f9d85bec134e1f6705738379c162e700705a68200416121f9d0629966ecf7525a290b9a9e764ede247290ff38205c18c2093b059d82b041cae17a704908308416ea0dfd0b9e82ef42fea0ced057685f4c12920e7304549d732e00f661d069c9dfeac00f5b4b04a45001efb527fe0bffdc34243f620c712f8582622eff7176d06ea9fd241aea17ed3b4182e74b4521fe721fd824ec1b2d43fb840085fb4df760ac106108288480f555fb8f9287d8cbe8145fb842987e0c10861fdf062e835741bfe0cf324dd83a0c1d460cbf234e87e6c18b60c4d2449837cc10160cad04f9925d2e5f75f9105a685fb42e6a4729059682a7418c217f1067693682c9f70c6b0735837cc101609f33a48523ee10a616dd0fa9829741ca617ff2c70833cccd06088d217955dee1c960b4b06f98282c13e64a58b5bdc332c5b923eb6b9bdc7e942d860c38b1bdc328cca15437b86849f5ee156216b10ff85b5eec4fa4c1ca6bdc3314dd3a557ba96d9cd0c56ad457b8635839ac1be6080b04f996bd2e2f7176d0bce87f9c102e093b059d87bec2f0e0a6706cb8391c2f4e0997040082c24b1ea17ed05ac9beec15820c21071093eec2e627e151500551ee182a2b5704ed82f6c1be6080b0be587fcc1136607b979b8e2da80f71f9d16099ca8c9e456fbba0a1820029f7708010fce82884124269e519065eeee12f253bb0be887fd4d1ea525ca9ddc343c96927b290bdd82234bb196dbb84c0926ec119d75bb86269c02aab7709bf32ddc3a34b08545bb9964919f4983959bb86269e42ad3770def24ddc36d4fd7571bb8584837243ee161bb8404884dce7b57ebb867982a0cb5760d8f0b5782bbc2d8a1ead04bc96b12b5770853339d85e8c11a60cf70b7b828bc125e095f06bf827fc19fe16c50f569a984df8a08db056d87b6c983a0df304058242c18d209f306c585d2c151e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17fd053982d141be2701ebe0fcda0ca2220ad2b60fc2c2418a60b233bfb85f343dda1ef30639829ccbfde701f84a4827ec16760c7b07339509abfdf5b4b06f88279c1a8a0b3b056382be28fdf0c53043982a4c9ede1f33045985ccc8ddd63ef84008342416120e3b0f7d8241c3dce0e5704a4820a41a3a0df106d482184158216c135bd91dd4cc5a2f492c289106c1312080b04529deba8ddf08010fce82c8c3f76177b05238271c154e0ba704738325cc70e0b750bfa82734f89a55f706c1821f4105a1f9104309cdecdede0b3b0fc3834e416b16f6f84f39191a9edf0c53059187bcc2fa638e70beb5edbe10020b090fce8314c16464c172ce78284cec5e6f97064982a4cb35e0d25044a83254122a7baf049d85dec148e0aa705d38239c192e0b7506c185ef4177a67af0be98255c1aae0b570bab82cec3e7608bb055d8341c2e760c470bfd825241a3a0df106d4821841ba20ac105ac85b04184230c923ba998b45e9258510ff78202cef5f23570b9599b6acf5f0ba50f7698e1af75f080105848314c3df6090707438331c3f8e0e5704a485f4c1a3a0df105d2836a415f2086135d5566be10020b090fce8314cb85e42af049d838ec3df60907048b8395c1292173d0be98347411ca0df10f7682f8c1b5228f10be650abe10020d09058487e7418a60b23052382a9c192e1f5705ba8360c2f7a087d05de9552c75ce17d304ab8355c16ae1757059d87cec11760abb068385cec188e17fb04a4820a41a3a0df106d4821841ba20ac105ac85b0418426b7b23ba998b45e9258511e248262410161fef0b9582f6c114a66dabb17c352413da63cf37cb87e7418a60c9305499e0bcb85e5177040987f8c63ad5c2f847382b9c12761f3b048b8395c19ae5d4abc17c7e7416460c1f3e1491f3c1276177b055382e9c11ce0c9705ba8360c2f7a0bbd31c351f3e3f3a0c53048b8395c2e7a17d305f19f43ac79f085306d285e94183e1fef3e149af3415d20ad3198087d8c409159cfb0bb9643c183e7c2932a5993ecb4fa0e1f2e2b9b53c1a4a0895064a83854d59e0d4906b28a702d59f0b093cfb96e3cb66a6df7040082c243f3a0c5306dd8291c164e0aa704738338416ea0c21051085f343dda086525a787cec1b0e16c706f39731c15f25b4b0bfe9742c12926f0b167352d3e108e6201048e9bc2c16e60b5918649fb5ada9f0801058487e74e11e79f72dc79093c3e760dfb0583825241a3a5b4b06f887b9c13ce0be706d4824ec167608bb043083744154e0ac705c382dd415f229b70ba25093e10020b090629823ec134e0ae706f382dd4b69609490f7d85fec12760abb052382e9c2eae578f0be987bb42f9a0a210fb855e3e3d66091d05b99f63cfdad5b8f85848275c1bae0b3b0f9d827ec1bce6006bec7c200416121f9d043e82ef4cd1e1f3b06fd82c1c1bae094905b996d2c1be209e706d482cec10c2090d069d82b0418420df4b347c20041612173b06f396d2cb75609490630827ec17f60ac1059d822ec184209d706239bc2c16e60b5923ba838e489ee1feeb847c214c18a60d4904f68a704fa1e593704008395c12ae0d57049d82cec3e766257041385b1c18c20a61057c85d12fa1f08530fe999d2c15a6086735e6822ec3fde0ad711c45643e161270f725079a83cdf2e08e533cb87f4c3dda477528078214c847616b30ff78350c46ae2b28b507ddfdcdf2d4a0f869282454134a41f70ff787ba4660217cb0fe5820ac1be617f3040585c6c13b60b2b07358316ccdb5500f8fab8335c12761f3b0f7d82b9ca2ee0948bbfbc7b14c7ee5177047385b9c12760abb071d87f1c2f8e60c2b1fbc2c24f3ee5b352afb9b7de12761efb0f739801aabef0dbb04e39f13419c179f785848209c144e0b3b055d827ec2fce6006a0fbc2c2418a60ba504d2836942fa61fef0f598247484a244f705b98275c1bae0bd7059d87cec117609fb0b7d8379c1ace09492da597c5a89ef085304e183a8c3e86235705695c3de16121f9d072b8255c1aae1757049d82cec3e760abb04e382a9c11ce0afb07338279c2e7616c70bfd82dd4a2ee0949068e96d2c115a16f92f8b823c4fdae66eb043e83214112a0a84a8bbc2dc4b0c1617785848358ca26e0995068a82254a0ee0b05040987f8cd62e1ec5072b8255c2eae0e1f049d82cec1576457b0ffd9fb5c15f60e6704f385fecbe2e0d1d04a49a184ae7a1feea83bc307cf852654b327d969f41c3e67b7049d8395c956d67b784008314c16460dbb0fdd82a9c174e0c97321b82dd43dda674b065982f8c2fea0d83061082df419c21f91065085d64a8c25261198085f2c3f96082b06f985fcc101609f3055587c2c1b1647813ffd83812956f0d09058487e7418a61efb0f738245cb696094906a4827b4131265370b9e98cdcbd6a0853062987f4cce960cb3056987e9c10ce0c6735e687cec11760abb0ff782a1c140e0d470bc890c6cb2c163378fce8314c13fa0a2305ba85f4c1d4e29f133a5594de10a60c5305f1964de2fa61eb3056983594f68551378fce8314ca0ae0c1f3e149952cc9f65a7d070f9715cd06e0ab3321b824ec1d0e0cc70fe38395c3dae5b3538f385f4c123a6f0b1cdb99202c86f1f9d055385e5cf2c20b74b41bc2c24f7ae0e5704ab85d5c12760b3b055d8209c13ce17fb2d9a96d2cc4ae0948bdebc7e7418a676d73ceb82f742f7a0be305ba85f4c154e0923049d83a1c198e1fc7057c9742af3af1f9d3f6b824ec198e1fc7048b9c79c1806173cbf6bc7e7416460aa7064b9de5aedaf0801058487e7418a60b233bab9d55cdeae093b06dd82a9c192e179705ba8360c182617fd0f7699d2c19665cc70bfa87cec18420dfb05838338412920c6104309b2d2deaf1ee72da59cd5aeeaf1f9d062985ef417c60b750be982a9c123a4560b9abc2c2418a61efb05338252413da7e5733a59bad2eaaf1f9d05d385e9c3f4e093b059d87cec122e0ea72e6385cf42ffa0b74bf2bc20043f3a08ad0f8683184c4ae093b043d8331c3f8e091705e89c79c1732173cb12bc36ec3ff6) (ReplayFast.packedGroup 6 0x9a81316f82235db0298414ac0994fc877ef601053f9157c117d98418fce8314c14860e4304a1823fc2f7e0abf0b9a85fb4fd82426306866010617feef814fc0828fd1f019f818fffbde03df030b09052485eddd6018f81869fbde06c5be16ff0b9785dfc2ebe0b3f2c1f832b4cbd9fb8186c0839a41a6e178f0f5782ebc1cde0d6f0fb785bbcd3761faf05c6837bc19e616c51473832b5bb037b734b006760619e660f2f6c0c7e7418a60c6305318398c15fe4b830f5f6560610020b09066087e2410920bcf06979684c199d99818b629afcbd30309f72b7298b7c2e5e0bff0bbfa4603a303653f21df64606cbda4c4540c096b142dfd81818fce8314d2d020b3d05318398c3ffe0e8f24dd9284c3d7e7481654065a07e5020db57d40a2a04ca7e61befd40c5d7cf87e0c6904c766a0616120a495540c23ddd601ca81a122a580315037ebf3a407ca07590208df055f8327c3e7e086f0fdbbb2041af20d0f0634ba2049839ec81f440986fb59034bdb5c4098a0c3fae52830b8782e35d1024c1d04bc951ec198a50dadc40c35e41d1a5c831aa47a206195af0816440c227c93760b5ef840c25e5de0208cf065f87edce902543f067985b14cd1a6c133c729884bde0349bb4b8082dddae0217d107469f0b3ae035675044765c061a124bdb5d80950fc2fc2435f0feb6ec061a120ab10b58986ebd6030801058485d043e8209e104088304418920a370f5b835dc3eee16f70f7b87e041c828d014a8082eb410ed8d0184bc935ec111ae5014a80d26ec1bede501843bbe405c001c501a59f91bc4b615f90186fb833cc158a89010634820dcfd7e5e62c480e0404106e4a453f5f831dc9fb61779246f87cdb020317d127099cca37c030bf737df9590b3c03424507477b80611fe0aff053fad004117df60185cf8317c1abe737ecb00c7e7418a6b4010bd18298c1cc609d3057b87bdc1c5e0d2f0b778397c147e1eff057fb30041af2178d5e0082154b2fa7da8de00c7ffc158a0e8335f99ab4c10fdcc0187478253418d25f02da00c363588021eb707279e42c1b3dc4018429b80042dba1edd0fa9833dc2dee0a2f04978257c19fe09792c4e831a4d77de001bfff87ddc105e790b0fbf5fffeadfe0cf3060a8285456ae09db05ed837cc10160e4b0be587fcc11366dff0b5b826dc129e737f05cf5b7fefdfe71ff22ff825a41ad21f98a2ffc34fc93fe0d093ebd981ea93ff09e13c855c7fe19620c370bc785d3cc0f57eff84bb835dc1b9e0bcf06b79a9faadff5d7f04bc820041612577f05a08278410220c110508828dc1a6e17b706bb8331489fe0b313bbf820da89ff0e7b04bd835ec12760b3b0f9d837dc122e17a704d383a0c9426761d063b5ddfee8fe0df6abbfd0dfcd6fe0dcf05e7835bcb4fd6b7fbc859c02c2e5d737f852787abc2e3e43bea1bfc30dcf2160976aebfc31e42f2a1f9534bf83204150209e104bb979fc13ed697f85849b9fc2f12178f0ba782f3c2e5e5e7f8562954fadcff5c7f233f834dc3d5e611d06b7519fe94fe0d772d3fc2e7cd4ff09df25df529fe10020b093c858304414220c492431571fe146e0a4f2c4e8373ae8ff0801058485b14c0fe08110508835dcb4c60c7727f99618ac0ff43bf05cf9156aff7f0d9f04a68303adf7f094d041b9defe3fee0e0f0feb82fdc151e088f21df5aefeeabe0a8ea5dfd8efc8ab60cf30b7f58efe158a16fea1dfd86fc3e7e4dbf0bc69c42a9b7f0c4d3d1f87f9c12760e3b3ff885c3c198a422931bd9bfcc2efd61bfb75f97afc193d7ebf87419284abd7f75bb0baf5bafea8f60b8d359f83314c57e17d1355f8cb24a1b56abfa29487cec2f764b4922dd58afe1a1e0c692d9f8cb241002473f291f9284c2e7e7bbb0f8a82bcc58020e5704ab824ec16760e7b068385fb44ea2403b32af82b4418c24dc4a39fc5de491be17eead9fccb24daf56b3f86629d4fa967f0d0922bd90bd480d21fcb061585fcc141609ab3f055d4fea47e553f87419eccaca7f08010f8f87b7c1bbe0a4106a09d8fc121e64910634929d43e7609a7054b9bf32ec7f17d105c699834d41a723ebd1fc2c2418a61fad04369c7cae47f08553ed4548fe3ffe0b3f05ff960faf87f1fff059f82ffc137e0bad2fef550fe137e4f8304c78260cb0e9583fafef831a4131e0d793fef826fc1d1a7ddabfefc36d4eabd5fdfb3ef836d412f25a43066294b7acfbf09bf04bc951ec97be55bb04c752f7e2fa26adf196493074198a7adf0556831fcbdbe088d0bda82ed4efb65881200387cec1bce717b0bbc8207c8eea662d32ed57b7e9152084d3bed96204800e1f3b06f39c5eaf5bf0aad1398831fad5bf32c9260e833148cf952dfb7438263ac5bf0b3705b7833bc13de64df05f7926ec175a086eb26fc2e34f1bd44df86f996302f1bf0bef24dd9c02c10dd48dfb44a88d5ccc5a477530f585f2c3f962b570611837cc2fe60ea3071585c6c165617430fa199b6ccf6a2c19150f50d7e1d1a5d432da19720adabf0ccb3c4896c42eabf0cc52f435557e1be24742b2afc34746749455f8be89603492bd595f845f926ec2dfd495f85848314c2dfe0cf307419afccf2b60bbf0b9a83754f6de1f15074a82e543f2a0855268f8362413da6f9704c29967c10e60a9327b787ccc2e66705f049d85dec174e08e728bb98e1ae0bf08010fce838ec198e1fc7048b85cf4bb3e0c6105308391415f20b7128bb8339c2dce0b3b055d83a9c2f8e275705ba5767e10020ac1327890c6c3e760c06b2cfc20043f3a0853062997c7cb93e093b071d87f1c122e5b35056090c6c100e0c07059d87cec1d4e64f105ba8358c2f7a17330b9e93dbc16fa1eb33e0f5727e10020c530bbd82e9c11ce6257063096cd4144e0abb0bf396eac9ede1f330b999dfdcc70d5f1f84008314c3fa64f6f0639829cc863e093b312b82184b66a1f0d061387cec12cd431f843d87f1c14ce5b352a135347edf2e0801058487e7418a60b2331f7824ec1b760aa704738325c2fae0b7523f79e7dcb66a0ce105109b07c2f7a17333f6b8360c3de6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe511062691ccbca230cad2c2669447dc22a9116c88926ed7223175f291f76446a8f6d18177f087ffb52230d0905f085f8415ee5c830feb822341d1a1fb7041883a2c1be609db15ab9bfcc13edee118656a5844b9061fd70746827ddac230cf3427065846198ae9815308c33cdadc1c6118be8b68430c230b090524834dd5501da11c408833cc182a2b5704ed82f6c1be6080b0be587fcc1136bc110658830dc2f1e38b6de08f90441bde56750656b5044165e09f70baf85dfca47dd41184bb8373ce685e4118b7f9644413eeb8110fe7951eb7023547b052782d3c3d9e0e2f6bb08233b1023bfe1065887b3c1b9e1fcf40088233c129adbe0c008d26ec198a91e0dff0e3f84186e178f57f07bf862d8ad6e0d7f0c3315adc2172ec7f0c314d4fc20dd3047f83314109aabe0d3f0eef85f7c249bb0bbf7ef8709c2177eddf0e6f85b7c30cc555f066f86171a0a4d2caf6af87c7c2bde106c787abc3ede69bb4270b0783c7c308810b5b85ddd83c249bb42706f7879bc20b4f0f8f820fdadc2c1e0e6f0fe784195ae9812b3aadb85adc20a4f06e787f3c1c5eb240fcf0ec784149e0dcf0fe7838bc165e49bb5b70af8052c01b1e1eb7082ffd23c30b2f712085d7d83c316ff0fff827dc1a7eaee106f7ba204a47daee186da837bda3020cad74c06db86db76d6e1c570829542e9e171f0b6f8277c2fbe0a3f6570aab843d5a5ac4d570f5d843ebdcae1ba918383b15c349bb69707cb863e9e083f427074b8745c20bcf2b918333b45c382e1055fa138305c308537a709e394cd1a6ff12a7a941d4e88a6c7539da7d386195a94e1047fa138329c37ebf76c0b46042f1a9840c270c5b1521c20a77073787b7c14fe0e7f05bf87cfc877e17ad3f5f836fb21c3bf61056e82ddc10be1eff22fd87dfb7ec397610f5782ebc1ade16ef0fd783a0c2f1a0bad6ec075d86129ab240cbb0eb90415fe097705cf8377c117e0b0907419284c177e6e7d7700acf05c0c21f0f6d1087d84ffe20e3b069d85cec12760b3b0f9d839ec3ff60e2706838261c104e09e706fd8355c996ac9c156308387d8cc20c1f603085c6c3e36089b06f985fcc10161f8b072585f2c18d60a4b05ed829646602a661070ab59843fe20da10f78820a412920b71269d759861a120bc10ba4825c34cc30c65609071987d4c20c655530a1d041be609db60907a987e4c2aa618b8d837cc2f967942f930e1d041be609f3071582aac149a696104158202c1cd60e15059282565ba81ac618684915ed68c2406962806d1861a120c1f603085c6c15366d4306f98242c1c9609cb0be58382dc7420a591980954441cca17853b3e82063c0c3422904469157b80c317d104709ffc41c760d3b0b9d832ec12760b3b0f9d82aec1cf61ffb04438271c1c4e0aa7047387d5c1a0e082706fd8355c3e2e4cb564e0b68853b42457b0532b8e861c2a17192b9e829644dee17cb05529137b3b430b0906298387dd442d7217b90bc684122a1f15047283394129217d305b8837b43fc60e851b6b87f24f4c21fd9070c7c6863f3a08537150829643f96082b06158aef42fe6080b05058356c1cd60c5b0b6d83855804208f1655085cf43e7a0ddd755082b4c1466093306c985df41d45eaa184298294cd939caa18fce822d415260b450bfe8375416e9e2a1858cbe2841be6749d0fce87f2c10560c2b0bf98202c14160d5b07358316c2db6c0215ce0823c43e7a41f105a27e2863f3a08530fc585f2c18d61f9b04ad8236c66020e155ce087cf44d2e1ebd055e85cf41b260ea30549826cc168a0ad3047882a946dedf7218632827952641d72184298276c1bb60df30bf985f2c3f36095b046d85d6c14b233015ce0821743d7a6e412f908364b26430d090fce8214d62420b194490837cc3f1617cb0fcd8256c11b6083b1980ae7043e7a26970f5e82af42e7a0d93054982ecc168a0ad3047882ccce7e21ff0c490c27cc149ab220d890c29642f962bbd06f9827cd6441c121868482c243f3a08530629834e416ca0d650569826243fa60d490be98252419260df1058e82d14aabe0a030bcc768862ef248df0ff77a88616960a0b061582965cf823300d910ce2dc2f961fcb0415830ac1be617f304058282c1c561f2b06ad87fac18b616db5c10955ec91be098d0ff782564bc5a0d91042885cc370430d09058487e741632b9c10f9e85cf415260b4506f8825241a920d6504c4700861a120b09070aabf0418560a0b05a5b5f035f830d090584829646602e7c16be0c7fc4176284c0f3e0c214c1c96094b06a585d2c1be617f304058242c16b60d5b062d87b6d2b81b3c1842987d2c11960ccb1c4796c441be617f3040585f2c3f36095b046d85d6c3fe6089b052c9a5852b83b9c1042e87af4157a0d932f9083a8b7383085306ee82bf411fa6a4706c972706132a0d155e6085c6c3e36089b064d82a6c1be617f304058282c12160e4b04e585f2c3d560c6b046d85d6c199616ab0705829646602d2c134d4827a417020da1074c87fc41bf21ff9070a9bb04c939d2c1860f87b141c3e6d432a88a6304b93a0818de60f4304183e1ec5070f9b57c8af6577b4c6087fc417620d090584829941c2a84c18ba48262410524d3b04a4663061a120b09047882bc413120d4932af82523a1831ef904e2826150e820df304f987d2c1c560aab04ed9a5843f96082b0bf98202c13560c3b07358aef5ba82558304ac61d061c9617cb06358236cd2c20a59198082fcc1bd217f306ee8292c15fa0e9906c987fe417f21ff11c5887bc3ba830d0904f98312c3e9669610fe5820ac185617f304058282c13560e6b05a5bc5051282092904c487ec43fe20aa10f7862506abf648c0f8a0c342416120e15059287c942e4a1fef04c4820a412920e910b98821449181ae418fce8314c1d06da4148c0832b5a3020b3d05318398c3d7e96014920a7803b48316b705db82bdc3f6e5c83044682eb49125b24185d69590d2c019241ac31bb603c48317af316f68906175a61bee120fee0500820cf30b628a39d3b0299812f94832b43d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9796e486014612f2c1916b0887ffbbf2317830bef827fc12f24bf3704863e47172297910bef827fdeb219791f120a1e442e9e092f7ac861e47b7220cff04efbd643b723ab910b7bb0e43d7230a3f51c86ae47472217a361c862e4613c20c37049b825dc2eee0af751c8c25e58321c391fac885edc2e9e17af0b6f8277c2fbe0a3f04bca0a431b2309796a487d64612f262df7cc8a16442f061f770417b72430b23b99170487e64612fee190dcc8e66441d06172eccc8d2fcda3220d770b7f833cc937616c55fb0746461d060df75c88786461cee09cf40c8706475d2281918f6785b7c1cfe0d7f70488260d4621ae91eb48836042ede0aef22e4b8243ad230853694885b743ea60cf705178257c1c7eaa910b5f926ec2ffdaa9186da82eb4eabe6fbf59209defba5238291054082dddc1220e8304fb60a4759220cdd0be7b7247d922d61106ff7b24693760dfed648e52456922d49104c1a4243692309816a48c260dc1219491cc4882605c1220cc5179b85c6c1be60e4b21bd6624711220a55059f833cde5c18891e8488cb24d1c2a240e848f82452123db11069f782470c22c6114f88832c4186e178f6d8885cbb3e23f71106c787dbcd376d61106f77dc474e2217770fe7951eddfc20bfed388e6c4412ee0dcf0f87834e58481db118562a98433623fd11053b87b3c3dbe0b7f0b87a0c44195af28106daa8c462efe0cf37df060c46cb7643befe88c34254a220ab10b5882d3c1c5e0b2f0679926ecdb76) (ReplayFast.packedGroup 3 0x3b5441cd20d370bc785abc1ade1f6f0b77a8e43daa30d0952a8832c415120a3705c78373c3f9e0e2f51c8695461a1208535528837142f8a0ab70f5b8393c135e0d1f058f8267c1b3e1f9f072fb22041b6a097905af833cc1d060ac567288303cff7eb240e728fa94418d60e6b04b595aa41be6080b0505832b413e6082b05c59c474111a40f2f528c35e4709daa51c7c8832b5c4820b094128829242f6e08f7758083a0c1bed8251dc28830dc2e9e0bcf0417824bdc8a20db50b97833cc2d8a09790741b4b83c8a30ccf04c1b824497b60d790bfb6e147bf22a8510bd1a8e4419fda851c82887dfc13be0979704883a0c2dfd9051f5c8a01451b22))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 47, 65, 76, 86, 90, 96, 99, 113, 152, 168, 193, 205, 207, 215, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 90 ||| 2 ^ 96 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h47, h65, h76, h86, h90, h96, h99, h113, h152, h168, h193, h205, h207, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R3.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b45 b48 b49 b56 b76 b84 b96 b102 b103 b107 b124


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 1) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 1)) (b1 : f 1 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [2] := by
    by_contra hno
    have : (pos 1).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 2).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 2/2=1 by decide, show 2%2=0 by decide] at ek; simp [b1] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, true, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b1


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main Packed33Bank.L1Proof (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L2Proof Packed33Bank.L3Proof) Packed33Bank.L4Proof)))
