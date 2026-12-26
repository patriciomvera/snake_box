import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844279480323) (leaf 14844413698051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309263) (leaf 4342031)) (.fork (leaf 4374799) (leaf 18143082831881))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 46732801187861))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 4325653) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4325655)) (.fork (leaf 84114854322199) (leaf 84114854322197))) (.fork (.fork (leaf 84116465000473) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 53332286906393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4325657)) (.fork (leaf 85216110813211) (leaf 85216110829595))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 17044242358287))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 70925010083873) (leaf 4227361)) (.fork (leaf 4260129) (leaf 4325665)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 57727112241161) (leaf 57727112224777))) (.fork (.fork (leaf 57728185999369) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (leaf 4374827))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 61027123585067) (leaf 34637770711055)) (.fork (leaf 96214717030447) (leaf 96214716899343)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 67623924883483))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4309317) (leaf 4342085))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62128917192783) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 64327403610181) (leaf 53332555800661)) (.fork (leaf 846815668756404478286534066198) (leaf 53332690018391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4227417)) (.fork (leaf 4260185) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 68725718605901) (leaf 53332555767885))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 61029942616163))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642281) (leaf 70926621089897)) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (.fork (leaf 4309359) (leaf 4358511)) (.fork (leaf 4391279) (leaf 70926084202601))) (.fork (.fork (leaf 70926084186217) (leaf 70926084153425)) (.fork (leaf 911196409186092210184163819568) (leaf 4227441))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727329415221)) (.fork (leaf 64329148440629) (leaf 68727597867061))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325749) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70926889607285))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))) (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))) (.fork (.fork (leaf 4456855) (leaf 101715631349897)) (.fork (leaf 88520954814489) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (leaf 4538777)))) (.fork (.fork (.fork (leaf 4571545) (leaf 86322065793051)) (.fork (leaf 120406926254107) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 1044890913106860332580175134758)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 105015105904783) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 134702322458773)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 141303955857593)))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4555201) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 114912455614661) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035269) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120410416455883) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4506061) (leaf 122609439695047))) (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025113807) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 4440533) (leaf 4522453))) (.fork (.fork (leaf 135804116066455) (leaf 135804115673175)) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [123, 75, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 1178595087991454503741959667804)) (.fork (leaf 141304224555229) (leaf 4440541))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 138004481728715)) (.fork (leaf 130307900154029) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 4530727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 135805995344083) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4555255))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1368103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416558759961) (leaf 117108256710681)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11678081070)) (.fork (leaf 12885426187) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 136349106503696))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 11677319203))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩,⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 139649654702126) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 113262583201856) (leaf 123158187999296)))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 15033983072))) (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 139651399532616) (leaf 139651667968076))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 139652339056726) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2301963))))) :=
  ⟨⟨⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4137099) (leaf 18858770448))))) :=
  ⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690608656) (.fork (leaf 32280543248) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4136995))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 24764596270) (leaf 32280789038))) (.fork (.fork (leaf 33891401774) (leaf 20201340992)) (.fork (leaf 20738211904) (leaf 20872429632)))) (.fork (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 27449098304) (leaf 32280936512))) (.fork (.fork (leaf 2302019) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3121219) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3842243)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 21543632974) (leaf 24764907604)) (.fork (leaf 30670487636) (leaf 33891713108))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 41 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872691808) (leaf 24765005920)) (.fork (leaf 27449360480) (leaf 29328408672))) (.fork (.fork (leaf 33891811424) (leaf 19933364344)) (.fork (leaf 21543977080) (leaf 22349283448)))) (.fork (.fork (.fork (leaf 22483501176) (leaf 24765202552)) (.fork (leaf 26912686200) (leaf 29328605304))) (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31476088952) (leaf 32281395320))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 41 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160443512) (.fork (leaf 20738703484) (leaf 27449589884))) (.fork (.fork (leaf 32281428092) (leaf 33892040828)) (.fork (leaf 17651712126) (leaf 18322800766)))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22349332606) (leaf 22483550334))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(endpointC h 62 0 2 0 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 26 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩,⟨(endpointC h 62 0 37 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28926001278) (leaf 29328654462)))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31476138110) (leaf 32281444478)) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩,⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 35 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 41 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (.fork (leaf 4309263) (leaf 4342031)) (.fork (leaf 4374799) (leaf 18143082831881))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 4325653) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4325655)) (.fork (leaf 84114854322199) (leaf 84114854322197))) (.fork (.fork (leaf 84116465000473) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 53332286906393))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4325657)) (.fork (leaf 85216110813211) (leaf 85216110829595))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 70925010083873) (leaf 4227361)) (.fork (leaf 4260129) (leaf 4325665)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 57727112241161) (leaf 57727112224777))) (.fork (.fork (leaf 57728185999369) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (leaf 4374827))))) (.fork (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 61027123585067) (leaf 34637770711055)) (.fork (leaf 96214717030447) (leaf 96214716899343)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4309317) (leaf 4342085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62128917192783) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 64327403610181) (leaf 53332555800661)) (.fork (leaf 846815668756404478286534066198) (leaf 53332690018391))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4227417)) (.fork (leaf 4260185) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 68725718605901) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642281) (leaf 70926621089897)) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (.fork (leaf 4309359) (leaf 4358511)) (.fork (leaf 4391279) (leaf 70926084202601))) (.fork (.fork (leaf 70926084186217) (leaf 70926084153425)) (.fork (leaf 911196409186092210184163819568) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727329415221)) (.fork (leaf 64329148440629) (leaf 68727597867061))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) (.fork (.fork (.fork (leaf 4325749) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70926889607285))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4489615))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))) (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))) (.fork (.fork (leaf 4456855) (leaf 101715631349897)) (.fork (leaf 88520954814489) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (leaf 4538777)))) (.fork (.fork (.fork (leaf 4571545) (leaf 86322065793051)) (.fork (leaf 120406926254107) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 1044890913106860332580175134758)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 105015105904783) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 134702322458773)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 141303955857593)))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4555201) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 114912455614661) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035269) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4506061) (leaf 122609439695047))) (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 123710025113807) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))))) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 4440533) (leaf 4522453))) (.fork (.fork (leaf 135804116066455) (leaf 135804115673175)) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 1178595087991454503741959667804)) (.fork (leaf 141304224555229) (leaf 4440541))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))))) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 138004481728715)) (.fork (leaf 130307900154029) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 4530727))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 135805995344083) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4555255))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801))))) (.fork (.fork (.fork (.fork (leaf 98416558759961) (leaf 117108256710681)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11678081070)) (.fork (leaf 12885426187) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 11677319203))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 116559910174766))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 139649654702126) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 113262583201856) (leaf 123158187999296)))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 15033983072))) (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 139651399532616) (leaf 139651667968076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 139652339056726) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2301963))))) (.fork (.fork (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4137099) (leaf 18858770448)))))) (.fork (.fork (.fork (.fork (leaf 23690608656) (.fork (leaf 32280543248) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4136995))))) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 24764596270) (leaf 32280789038))) (.fork (.fork (leaf 33891401774) (leaf 20201340992)) (.fork (leaf 20738211904) (leaf 20872429632)))) (.fork (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 27449098304) (leaf 32280936512))) (.fork (.fork (leaf 2302019) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3121219) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3842243)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 21543632974) (leaf 24764907604)) (.fork (leaf 30670487636) (leaf 33891713108))))) (.fork (.fork (.fork (.fork (leaf 20872691808) (leaf 24765005920)) (.fork (leaf 27449360480) (leaf 29328408672))) (.fork (.fork (leaf 33891811424) (leaf 19933364344)) (.fork (leaf 21543977080) (leaf 22349283448)))) (.fork (.fork (.fork (leaf 22483501176) (leaf 24765202552)) (.fork (leaf 26912686200) (leaf 29328605304))) (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31476088952) (leaf 32281395320)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (.fork (leaf 20738703484) (leaf 27449589884))) (.fork (.fork (leaf 32281428092) (leaf 33892040828)) (.fork (leaf 17651712126) (leaf 18322800766)))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22349332606) (leaf 22483550334))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28926001278) (leaf 29328654462)))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31476138110) (leaf 32281444478)) (.fork (leaf 33892057214) (leaf 34160492670)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [36348583872420101510567642270797826,4714380351965818014967838674948,204715715923834479875035254791665913863,42512821916204311943080085215842319,180786690887057399296261342489443831825,3763488851832612090560235606042,32886730854116157514563312765433374896712696565791,29856974738307891843248747082846243,22068687851214777970012097658523689,204715716399240931661029344854877540395,43567269502090665129625028923592750,4753999269073820604872522731571,180786691055414826934773596026428461110,3169205089899514502266808700983,3644650234838908665822849798207,24989711405599679413259709092335683,29856974738307892383682901658996806,139865002058,149533528139,136650199117,32027168942542960988239,146311647314,146312695891,142013272149,142011240536,2341300877964058310528334680027441021751385,310731422901973498258526299,42918648374063510722972253082226781,3288099320137791868688260272222,3288099321908733349556975439967,3268289863133344097525284802656,26854801702185222375792807223038050,3169281252668872079474821173351,25962752021863400093065534578921578,3624840776063483376198047174765,1644360053834124851057981014944967000494190,265862232723678548598829126245079847026,265862476172014914599720371987679809651,43162096766047774152942870219264117,2896553964591018391556215411051490582794358,271180036964453118732863071963556089975,24989711368122979023220606944546937,24990355211791360284353322327609466,43242750948432238402841872903016575,271179793743935201531046476141237637249,29856945013239396743135804331036808,25962722349988821341376621411569806,265862232723678548598829143839681810581,2341300877963929563555027474510490168103062,760349891013496714025773096096321950924712764856275096,760341120219373510069379499691123885335545539798700186,180786691213871151963536491380830638235,25962603507745050016945417319125149,289791500822561956476607493682885169310,38944762046103104066176506045403296,337644439194159096572332202881644892321,311059879228909325849004238567654428834,311059148824479106845913790120268009635,42594189297145527381072347183255719,35374632025900666463176820036079785,244587769029903480873579303445681705138,29856974723800339286011030179057844,370210605675735188022168430346980233399,113278777098418822272698911679437475072252835991739,41945152189828673927506035142103231,3424329589804749168920475707445030308054542324329608958339328795054278,2733473160643470340087429075143,364893693692595524530553202105858855115,24502874109260193320881697697501390,265862475864968302991017218532130722002,3486193907448872446047302979798,22392612138036380899976930207600858,26936099741556029352577140663914718,180786690887057403723516010550748516575,42837340469862738669863241236418789,5268800961895575607762986799336,5189572799381311270169442849001,43486615319706200879726026239840493,364229079932416571308440481596694270194,366887535923986403054248095717254959347,45110475893359959425771834543509750,45434994447018386152554990564086007,138791063800,138791981305,41944676733798531495709248820711674,41944914447302065171209562179834107,5120248157181329974775091892476,139867361533,139865526526,139865788671,42269195287456958222492404841287936,145238626561,359576781709455861038937973864737476866,359576781947169365753277156885713064195,146312958212,362235237701025692784745587985298166021,44218049870799285927118155486925062,140937695495,42593713841115384949275560861864200,142011306249,142013010186,142013206795,142014386444,142014451981,42918232394773811676058716882440462,5239090400952726481165407817999,42918707850803954107855503203832080,143087669521,143085048082,143084982547,143086752020,143086948629,143087014166,43242988661935772078342186262139159,144158789912,144158724378,5318318563466990818758951768347,147386044700,147387552029,148457951518,148459786527,148459917600,367552149684165356276360816226419544354,149531955491,149534314788,370210605913448692736507613367955820838,150605697319,150605435176,372869061667305019767976044467540922665,372869061905018524482315227488516509994,43567923175537542188611362084786475,168822828084160063169373619486225305900,41863963074673623860926996015354157,43162037289307330768059620097659182,8762595218031459531729805416698159,8762595218031459531729811590746416,42269611266746657269405941041074481,168822178868777292876783065939612930354,127614650230198544068040666104337928499,44866631331544772338139712624660788,45191149885203199064922868645237045,44461220852975272587126889360789814,44461379309302662587322272380752183,45110416416619516040888584421904696,45435014256477161523720047385776441,25963197756440607443559670334099770,32778889669979767178158737272541499,32941148949227127364717948587413820,26936753373896771997326899487871293,2537314159353602726922352380637617653879103,30830976061325863755319075576123712,2931508511770125558515583160641,2931520601028285667213412929858,26936753373896771997326893313593667,32291636424574613711617968346075460,3169281252668908119266956415301,3169281252668872081673844429126,2852329916837526664636671988039,4437086614293784211702045217096,4437010451524426632295009489225,4437086614293820249297304686922,30830500683885788332523516058833228,30830500677841897104213320446415181,5070913132336882679712627822926,5070913132336882697309108834639,3763492480381300689683561189712,3486156430305742534773857849681,3486193907448908483642564022610,3486193907448908474844321943891,3486193907448908483640414966100,4417277155518394959670354579797,2674044787859293618926168248662,4753961791930654664802058637655,4753999269073784576075503767896,3466384448673483194015612342618,2733473164185317259833700913499,4991683760158784831759117455708,4991683760158820860556136419677,2931509719957967308410813944158,3347527697054273456135469601119,3684254645279851767947855532384,5031297842006212819711761977697,4991675297235325671585865273698,4991683760158820886948711502179,3288099321908733349558586052965,3288099321908679299764377227622,4555904681762703998716461060457,4555904683533645479585176228202,4753999269073820613670764810603,4753999269073820613670763237740,4575714142308998702819847901549,4753999269073820613668615754094,4971874301383395579727426818415,4714380351523042100809141457264,3406956072347351475513652416881,4437086614293820240499064181106,4437086614293820249297305211251,4437086614293820249295157203316,3169281252668908119269104423285,3307908780684086572791647113590,3307908780684086572792722690423,4555904683533591429792578015608,4555904683533645479586786840953,41216362206317068411627154429088125,24014927634359034497631122274652542,3486193907448908468247252177279,25962603507745050016945417319616896,26936159182022499016046890506031489,29856974723800339592255804840251778,25962722369331634563314672255537539,41216391921713714539212265485668740,26936278003712760627722096963096965,40891843652658051479112226904379782,40891873368057206489992163032306055,28559851261624356414445016544874888,40891873368057206489992155247579529,244597423605431251003163463579737821578,1287202962678927056298359362745851655836206944544625036,175400714450346771851381695739424308123924785664397,354244615838900883189965544579389297039,1335104410307232928501744674144790134219601063127224722,38944771949623418457329287430148500,270518505991866497554382900825954390421,6147447124812327596322330073116683764850350805832470578205998061130142,265862394982955378107340423002442961311,265862476172014914599450145013847560608,220660853759855111717377115745044271521,37321971167508361692587715123876258,34238985495089327314007140776120739,285803330275256584802972368094839116196,3288206918668078472369946366374,6228714456837420162823453466261041760933744854430121922984,2983764622806425916698300376969265524183466,265862395022569459364706811967606886829,303082807244587407241764982834264805807,37321812696675042520708286523019697,37321812696675042628810070742700467,3479275619725248328983523385117586881175982517,38944762012251852933385782236811702,163707363415856724000925370810305104239307542401465,38944762046103104066194100110496186,2874788520043643710325391624171279861748155,24442999813296436505318398341138542799347356092,4282233127266247505560042566729314347337978301,3746884554131760994724474461358798584930210239,25962752094399687247816819930993088,2989209139297966947522438753201266093920705,2983764625646537728249396515536126483567043,34887626399937359663845067264856516,760345506196178255317212481390793485834942721522864582,2880193821469335973430541766318724724396487,25962752094399687139712835882324424,26773880095735248403402004212552137,40891873363221060489695665292317130,30830530399283615249887734573470155,92815524264696251105940103136656757633790423011789,28558900489821163060016115469488591,8141604095638547892120304075643675190909192072249525735893,5620408538847735341439116704470729969573630423,2068999877609126981555367684919829447741912,3486193907448872443848279724506,40891873368057206489985562741314011,3288206923538307164594506207708,4728248030571272513877362856824835262816522718,26286993318060046824709804441833951,8141586134879372922817173994998779313848241154857617166820,204715715923870747649659740058528387557,174443973988401363246565036099699655027577094983116954663274222054,36997412994932088985341109347815912,40891873368057206489992157663498729,60668581112232381681842144953609831217031139583101666813415915,3288099320875715681430851162604,43486476661956663344217073532375533,28558900489821163132080306577183214,41216391921715633288841700593537520,37159860451945310204367207345000947,28558900523671823897003079251268084,40891804032533788688449568587387381,38944732330706457938591391767597558,10544832519685995402344480995411874415589267173789083832823,303084186616800300898129499820508058104,28558900509164714133689522582950393,6154876281482826839552003768441090460240063201800580567548,25962752021863400093087530986476029,32453905642403350847595833979310590,34239153854934670125724527057015295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 247807488634123271860365437222441334397521593931983529329921877701750452947774989247997882765362518317794104128146483021193484858687386052650377067154095765475390363270530651701505490129311501526534817088560295371066955799678625050781309634148336034959489552856431543878997315086771141212789539627456833155895771606772820285602400604871902122200640120833522608826745886627861050725416937487105609527604451229727701971236927982057528228161250038500612405158861521428842674596495731270721145897639405937501708136335689377177872743015932832598575086222608289356896517557075728393816005602532354630832815272888333347268401168955457219297478664454857021419483951633784690380674591378215973573166461408522713309021750338058780307938398385174393546231359111086639626386392640597898063533304978694694138269103824882055729607011938505465930531366330838700622118865425297086854423085620165129011973888046230280356624535075233586902148306512305666660108134708201983508358187238934761852922040076784837221657519232524214875324402316640694884491871835838802155101561925100921000474017700716050760048347181436378755964767859705747073866624592946526619982665005818761502692916344015309696690735663136612999229325332642463751409963277457851623501067301624416579953032675057190327037081794750421952815158977320136440688965963003360852085960760252210187618131088890007178296041436485943718858252505169399610788039516585154362356874493256734106923961832643704683439324131287941563284890824024134112417849471043050345528368452035372937387890818417801060343103109632533092989352672950476354165200547053647326833324284629940248706348030330222120959281962476838357332564996607623519101120229582880390098074541710250855919970916390041148056068969664494301501497231796680199482770310567053959901178242541510521719271249946642997673260302968730985073927193836614069337806640891072103195260827061035638495621068045430321491033543376675564550450771514889203789440267276177287084719124500530578977777136561504983653054865131994489142729855856352876581243108234115897635311392841992893371902107201660396040052140576297026363123549569446858912032673638278704952387125619488508364576639533117972272890634983544966859086491903292449778131511540796122349372602068237749279225056625446885502260661444640993824437170352047753981064098953015906355326026173992235904143817393621895058006021279295570225016143413580048127883475195305735592755934393017770834620255712560823165361101012003975143303093648718594958007747005073973681641033920320679140734144916251256685796824889263142726418442241371597067035336371754002489876115271612928137859966349884107146238838650856583898850069709548179465824032035406447629933751750284766297735999429288105256575687624394924341058977816895537950052063846798255923299862290364633089200897721367004391187041087989582997330880384122638853165446439597415470714489536110520898629667073098534294213370691517661958750071221757682080376781577341749056311006604991007465107076040049134923919392008655761064908838700597606407145100006573955392376626424932304927618249615385310049437232343241024226421783254994147887158581946812986328930739787982335841671796135580708085587771445040430961010253050590802809784743506306808380456024203159855069309811249635151173669052143195811593312723830830932928402358901547869163082651390456625316313723147553120230526425548625357508635150803719749559327650169330629620733349545837917169127428014888420280965682035898592197433930639896629259408505870891547841322517927445820267854981182705962484788253019843201239881650589822923946153312963589900972421550690256113573868498687209400305702696162838264735562119468233147649597869979273684513512512374281075591689702230768780897607379407054972483868800968848374017028668710683748829783918141913397018647921741637203020703487863524728521230417701238615216822850866384129287588181572595537131244822280613369333880009623138599659889966001645037538073461684465567999829659639463417697841717629017559480639062631613653531299404807564174418856342374051698678183229396491969614758716708986475451674560406693247257629367369141677219322280706215830299570686023942076676776378879132030941865939663562418829908279317769891908976420479596260026704218032898721412976909175747033933157595232690253897232785368369512545098484186724349951584546663037011622)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372203474559489802933572223882201469441,4991680133381362016668612301317,751327671079381300143742187551609514912241527158018569,1644360053834124851057981014944960557257235,11329965592705742302116361449866802615818326552,25962722369331634437194090674426395,2482843722555726864727908406820889285628445,303082807244587407094082820692123062824,25962752021863252519134941309997610,29856974723799896564157659196330540,36348613611995263976402144514282030,22068687851214777970012093631697455,30830530399283615051696364278157874,40891804034950016725963358953181747,204715715527663444600999124053932511796,4437086614293658086717048525369,28558870798603771284565122683507258,52093929536524157817418,51025628830409587632289772642438885905248468915489325086347854,271182714559505990934475874395163988562,2814898825899734948486219871193763530478163,236968727547448260767086522290024252662352056466834517009813836376,34888101785837554388561591849423449,289791500574969112473386972039515607642,289791500574969112473386983034631885403,289791500535351403996074101564446773853,180786690877151461277913056608269046371,285803329829580036330057194135986016871,121319087369427989526499044688662689905019254313577,3054543353746787132508587269448883001823851,36348583901434321181318742463746669,271179793743946081863423007803809993327,200727545634048443732645679314963468913,36348613544293647100473241506714226,993845963730354090201080174089524756296421469681980019,3169205089899388377286107468405,22068687852419423748623281525494391,30830530399283615249872344632398459,24014917718748576448615305640972931,24014927625896258540359344638300808,4152127990820226573958276153550868164364326363594021326639509989855882,40891804032533788688447365806035597,24014927634358739277657348667314833,180789044280397931634582743388680098452,40891804034951787901624815785349781,24014897915335315691232747059417751,24014917721167018437698118224188056,4437082995780556760633517314715,348267877318712142683245419468543038109,351586159847331051444157930458828608158,269853892192079511245992923622449025698,25962128092829455029901055595909804,220660610242190476886619678899851104941,521084514452082658616742580,162184233775764140360870569237741703862,25962752021862366931282220647486136,24014917728420573355390289171452603,38944762012252443247195142530568897,38944762012252443193167342312886978,311059554472671179879322269063951553219,92814899745814746227414344043759230028948877284037,36348613544294975410161736666747591,4437086614293820249295156974281,6228714463779597514417037719306912500573328946035108549323,40891804034950016888066559675470542,40891873368057206489992154441355983,289792230989302851790598324310127547090,271180036964461581656105927390750479060,25962603507745050016945417319387861,25151990531790484444605299572282070,5387822154583283352093532558039,4991680133381109799686920508121,2896650335486922270927977336381814061732570,271180036964461581656322212317681586907,3050580465614582504431130120925,265862394982954168886372903193915429598,30830530399281401352353118770598624,3169277630613869768457377845987,265862475835275876673440246468148990693,33103002145452433817909320525550311,354244615838900884223001227105633669864,25962128094038233131441306458690289,180786691055414826935007816193742738162,13535766957514602855769062437009804349227656935853673878262,3005542694289365978359956351844898689716985,303084186616802718602122595749840818938,26936109651121710621469832621757181,303084186587093367470663023254363706111,22068687892318255800852101250421508,271180037271499726651875011740520157959,271182714549567408672370972777689912072,927990703253169466154378442547320940739615716728247051,2482854357028740152473468802026570443395852,4536115777825355249546074100493,54455112777958980424462,309730732342969082876263718339552940815,1426203646406363384273394832144,34239153854934670125724531620418321,21905774902143333542426947486847762,3288105366537777359709937373972,3169277632975053047279622984469,3644650234838854561045811729180,3644646608061449760358647894813,3169281252668745956693143196446,2931508511770089520916028691231,3644650234838854558846250685216,3486190283032686928783437370145,29856905399158139755075597758927651,29856974723800044120025480812860196,5546266388730122256313482351398,5427395123654208079483262866215,5516497788721093635854842368808,5476883707463961467058070393641,5318272621038750063339484910378,22068687852418981315028874801877804,2931508511032147689380639904558,25962752094399687139728229582410543,20608176085500112393617511238832946,265862475855098635551324661907005346611,993848156205877428237179536917616913653569662451258166,112692759038186976157081186305158818958779754252025966721766200,7405832655301804404521746210157450099587636540951109178171,528338069369770433664979773,27422946905149825990960749471699774,26773830569670458164952863059579711,8762595218031459423623622881809216,8762981469831269181649889574097729,43162017529416284924488251405865794,41945072953197184699051416328704835,42918628614172464879400884390433604,43567665721489318332967196431586117,3169281252668782003083959243591,4728297049178066305686955455784187424462181192,993845969037969559076463646693601009167681156938830665,875470296023690596394677211002133566475328172980013970532478325578,13046170502201543743410023302569245081415803335084165141323,91604100537483805363212973968933280778681351062724048073462604,3288206919405948228712668894029,28558900509164714061631926932869967,26773880087272767395863820668867408,28558900509164714043613129840005970,36348613582981044467807019990553427,388070205934956382462776150,200727545039833596032168960623320175454,307104498373771494882153311,25962752021863399894898354881598304,271180036964461581656322210144965104483,180786690887057399443330880924664697700,2765985240126282349265616979947581249819494,303082807244580152652856726250561213287,890299925579738155510380265410053210177052522265915014521717265258,307098595055344753263907691,307092691088311704374088556,40891873368057206489985558176895853,307098004867629581708170094,307100366303112178082124656,307104498373784689021686642,307100366302975838640280435,307099775863050291858772852,307104498445846681106125685,307100366303098983942591350,307104498661913910103642999,307100366086899813549740920,307098004759420045348967289,307098004759534394558255994,4714380351523042100796253967229,4714380351965818014954951185278,307102137334557287205180290,307102137442643678262072195,307096824095715345620669316,307100956238586188086514565,17841979199965359313391569678112362259917837192,17841979199965359313391570858866112563914478473,2613538739745701888620248441083411248321418,2177975977045039327527820152605235309056907,319035328422428814844518722590063596430,20339662694106804660031618323319847569590588303,337644520363417635294140503757097931664,2482868979834837340332711934087987131061137,2177975977045039327526787134915103917872018,168831104307700759727837183830066074515,12132988410529487845262913324741374078703899540,92815524346369336078631532366491218702825454736277,20874880581530969192375888160014744362070446998,11330112618615248299582991630437762850043106199,20339662694106804778865399171257193786654331801,2482868979834847229344587045245426023535515,303082807343622610384487175481714807708,180786691213895330036846605238414873502,1481004571746467187767210688394810408145823,36997413005813602061590875504645024,3288119873500074831258585699234,350923493198474048044319940170211464100,26936278024267008336379222115619749,36997412991305459100454209546621863,29856974723798420806612965607773097,29856974723799896546138862640337835,1502774003571804642285809351419079533106093,38944762046103104012139896580641710,244587769029901063021976166756831957935,1595404420867097256681728889255074673556724579534214067,21905774902142890748511584419681204,180786690877116401986188154424785015733,40891873363218994112033057020744630,25962722369331634455210688206869431,903473603666621248640077769668901417762768328586207504303445513144,20339662694106804660023147578441200143488521145,1530005232583052626827539876662878144664508,197679426354714276046078121369845204807625101153213,1921986594551649649267268345641602916651968,20339662682807068562215605737969866606268126145,20339662682807068562215605737933837809249162178,33103358707245695955364507380618179,265863855375867962913309200400767259588,337644520363417637064811762051101103046,38944762012251852897356972601283527,6670228798411354295501745248249089763760267745608138331080,138253991913213185178547718289151759306,6228819238102832830536411898198665575206750208203872375755,3644646608061215570974169535440,168829806045311986642802978378218902481,20609265654097761733460954863506387,20609265654098647285262883978875860,168829806045304732054867622475435774933,20609434005480475819603176643236822,168831104238376118413894083522633012183,175391526543324977234647383016854842881073394095064,2613538739745424582797893724418202455643098,168831104238376111624879770450149118940,446097317110909466358944735,168829806045311983838897879174367056865,1383053106914905528616403717160152161752034,168831104119526621087579889357268849636,2221506862812799948659614123184756757926885,51026217428439573146002503855925077927526420495823320274834406,91601697279134055162853335837140792540273570622253302885553128,94017302636255345523074643661781346624582930190436893129839593,20608710943309769645166087969215467,11419359170177009375143014542651196351712760813,40891873363218994328232229829514222,307095642855620262333780975,18824324472458768444223765541557234,44715231907040337171443,28272977366040137176832662127066676694937177878383675857604293271357920255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 87211333111320955100863528031159004160815659611144734741359471987594707293436801360972857689206208319034124433250362769021159648009811955871364736067596666177095912835670795123304097611336261846659574601836624515018313073364614666159849110323093260785740503277803425660085017080679998716637128459862082646674394058486415337342213819578002248413056307974139703579557312444549129056181793336312981667070145535959097279636963377417448935752640722506216695119521738324051681330124518587719081609118632796677520342163788422783714004718196104235867470925585631940768417704942853445750158141184801212953075600518721665344450863557280518867967345966511472000756610871352655539947785062082203428126893163078318849305162431951870070091962896850228786842442637624593678962961055731851530989027928293464142709622283274373808636959366595136287582380080131107783054634563062616408685804875368972859834989366575443703363671441307115722179701664835284939851866434912747577863702088489767689340634042899377717394591866838382896867955764011343018048125861616078088243654409127416633476555337432210642818288984727394328610606937834068802580122111615552154509778247511010070442342267323870932062400164577644941989668915362481557369340819801187656589709889819510515290191741378599614531184991430632195801240231236733562257303784937394933539351439671477163031808815601660874642904353753063555330454873472977936754612786302558116361104271926101085785528722021598416778741047154461911697773449297501586167115462504004397998107922435714150788391672187864430872413832128102223243016371825590792120482798182365224644377851344011025597639552095221527232830876541814370731592385025025310393477146558212304242263750860120670065948567511282851713321789410433329708821602570977862791908215813767800662314485936125642873446548705729812613295902038378343011690169641210467869177527252604129759465195936144069781534352132949855924849707701281112716302199402621819590920154971051933102185115800635139945718528650227058797776996275690252865312411979611155519099231150392357802212316375131101991944602550400436573149734704304941470099065186545627293100187071755032762240677741551000883216429178977917740720624853184603804730917736237807766366168226873941566584682982084276706977641412739751994513468539425052121333358778183089215350972932099990738154872579506581940407597967856089351222778689045823946706845680073622567023233263050193369731669852713271836286190731177628070247077953209439756120656911896783837530103239613200948023442193823711234530877923327339667402739862989827545117531052755407151902995835612818899605232965720498159482221498230586305972217983194069977669931601347472123732738685727251407001663640396838912922855582442091478506558954039276364055463113543017643648677678221833377645248133757318146646072506627173968504036524666051194821279438130402821895061156589818706047732139406300129812119050296965441536170890163859659740813675572614222881708741114463420458359253121748001383285483651356390424942867374487627592453905666188477339784055352715915106854137692462031868753871022909430601854125030291304572099852904287865777436046203531670477964831669151973217889567384830859413967631991537156019391061913490915499631174400919151878650406333330131098620612244148278884660897445728625629560630773363244181263059790210198799181043824427889402101409115914150081156076363302611755511833026719036735981012035063009029232506358429477923567574988019670621913953002063525867466085948478144254622440573523495391155877809445418590704779005804480115766204370713464114117225989361880890966596399923754764868660870397100996691342334530887131102968758641008661787668132010913854728569987259884593388189032726904925950517284505585935265893554483067134625040221553146902401364140501801823605226830888765571865337904821249623447049965028674982478736034185139915683590665953523002370568218433757675759554155896980577442341464701304097038976836588872048668682856269915137079938425299896796347648452269248970660804464119685691451448165374554068309008751104068973036876641458846136078422043314026676206320647030862072936026478880083750167683742381705069882763183820332754440487172548229721900589543830318810383272380110519867687902)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2989209139297966947523619344821983505224705,20609027921241969256234967634842711,38944762012251705233330202360157281,11230887676644313469867272234089114828805481027190937523298,904041075565377921906117698301859367216473538402981041,45058024420547503438778843433345196539342145458005539204402715844561081529,40891804034950016671893775145669819,45600675622578395649215,303081509101040876746742897576557941952,36348544258338844324355649970377986,45191149905757299415808976963671304,310731423478581585656943881,4991680133381109779898933351691,2983764625646537625490406682335682154566927,1882543288761545538445824322446411836020711297266246893445282106372228204210984208,20339662682807068562215608246727060630767146259,289791500822561956476607513468725761300,94017302636256075515629860738104116546876969105870071853094167,107677697782156332955455546982673157297491663838976164132885808,112697712201474087053941991988426826504496253620646727108531509,69453588510943372952316738626847798577292819751587057057720695155825296989411923142541092619110421994,3773350051625434138254670108140,372204448214187186445011422085890053614,311059554472671179879322269065293731311,23366871025121762678820335533168113,350926332983410195683655685715863606771,370207522650437814187655836135850776052,1685199085051895914015898220603048354278323534860921597487499572254200,20339662682807068641443770760991398224311096826,374189365104777905589210038617256006048644514963363323,903473603666621252659564122368338326072076526067352401456620901885,168826073289571400750814541487950697983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5648545073387415555901105788033643183619692347693503885448331176085871404135377529274460794997762046073578529871013030608977775693611503568600158390583438460856032614626487824906080560779753289347553609264421198400694094513845332694612808171788232559732205699092558660149246918016907237364920424313959624375655063327877351291585947577700961977042076032918874186693658843618809958601629850107811143645591722454854913390190466889873469935511442839258390076457138876643835868977409949069712107800867805875150466396791402988960079467757079551016871727341909346717837432622158507679758306250377222329819351600521281460530228346722930752736210212232693713403958626733064086438859246341158454229709809175215902815351160899465513504145629151342776501247557870638688655659169515969005760271541054491852179925739424634399361556353933157915181715179111425005739462756255400066189639056988691258308272189048658467080094681267696080535560187726999975856702699927662001539707246457838066408298164157772886673014924763219371013570913315797367771815718385752647774515546541649742264788154480449758747570767937998847658392057687798358410421779825460135252138017806023682316170155097924734351575749735979170936993930075357095730074656101382252214385806146467140644645765220436053798256438305448315160901656916894973176691753710153521084589179134291481346661094382121241791591289651215560227315963705290386605670513004296608241534199680620031475562796347655857794629226224512789697948730450680029177194769935894629391468626375189092072896272239893091559293416955127667190315613147458415091788496833826053073340711559555816290454648194559044978951851017330768971463773640875014504189385768337747556688036447352413295487659355504763663748603331261451253995582411898264691441110824579725325888807621898394085600801634888286381156945838046154830565514222791068872984468571875611987778585083099118121103608704229539841502897838929735780759518960439339444793074562571824835449135054388604576105712984910435359592859532655470852173988281297250113446711432450296832095770918736121759477815780734627343263027597906997718502456527232699205604775912383177092145994017274161250266864160177092746188626387245273622513113524475362218139694305310445535776375581746615107195137732106576055234198303161084842679629458333462050851040366248257845070386907702563428838585002067444170836172991158670775601296142963567131120627653089545005608830591034715448306479095856047332204855731053488489059424781851178907246000198632923903474940252193606290002633968179177318640689241502297463153126042902368934639609429480022703646418235103908974333703346778299671949268559713995388030496785579239109147951766676373190634724700534484795344184870173962222615028354402504527662793891954098561459943187636162633331605317580919449948900531409280175292883346282084038720154510884383590674934721936303516760229497024586424524179288841610508845829544495569052954266455102093631389095663973134155271222891705896645953606067881430311781166)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [18418567331989838239479334831396354,136926061724209164176963477847140767236,33103031852386599208192030580413958,6228702484215516477218560854094753202577968806311088821778,168822179037201213796971707679280240206,1034939117892732830432699708830694180201509378465461241416199933440854507129709595335885690498,212686621748657982367621637866387248772,310731423478434249486374534,20608829787971539804516355685750408,5620392201970728390627142632929494509331519122,20609424062054540361864514261915285,25111423198109535113332885581654124277511383157483258131879583,3268295909090913988742438033056,2416733410593332912086616512161,2248356640289046589891889731234,446099678294150901181552291,3169277632975053034082530236068,186768216868048416360783676347496109734,36997581370494353021875997641021096,4991675295168948019971099367082,4753999269073694484289868011179,2482868979834837325817631916322292882478764,760349891013496713359049757315645183597843117794268845,106865794048233695948780820208650377383314146775401430406764207,1592550110132024382740481360176909799977499658362656432,2060145019191591904061881325233,234620424716309014562779574406723245746,271180036964453118732862843232924767923,350926333013140101358080030046031255221,21294430418506025786934206514259845263562551551954648928949943,26936109643867417779956117622101692,92810974248347523759699649386025763366454081722048,3288235946022209299714379650754,43243335325048703648575686997055174,36541956938209240966662420811063165305217582470856,121319088017330268441941222807873188454673724577481,1069699889406013868998261839564,3773282345876217279078954276557,168827534078627216128399052611515750094,138253991962742876746082888319190013648,36348613582981044413735236354479826,4753995642296361760984998614739,1287202962679106736687261877935975113250463131167528660,15701532284777997408693951039669331935401219798,26936278010966315509361283783071447,1583419743359142987388688670030970116413065863226300123,370205900027974678770231356408006350556,70713415551496691302927456543074248796921019621995924875744991,22392612131991309025996220290668256,128626952476903349506499982482073733491803029903073,36997412993723163165631924589041378,271180037271496099726842235054797362916,33103002166009043196203233568364263,36347989618887069809970804823987945,6228786308278691303830858555485959812455237087472497596139,4040897443360881755720910542579,311059148824475478297567515156626937588,271182714549587963953205421798855546613,1383075706873869063407804656958639217972986,3288099321908715335158465959676,3466384448673411112218627905278,26936991098281375648866253807163136,28558870798603771284565109798115074,546329209269126762632302446688593689638892361587204096438724302598,6147526108626500119588033140496078706374490572538022899691370819622664,3169243775968500065764688533259,204715715527662235232439632857025091340,38944762046103104012137697557387024,3169243775968500050368572725011,2341268976410901087159471533793017685514004,271179793743935201531046476143653558037,36348613582981044305651044321105693,2221504870350406302625161279719902338651935,27423036036831769076487460338374433,3763492480381030438511077398308,6228714456837107865269747637016465564605525986262002898725,25962752060549764190503218990454567,33103031852386599208161214190032681,25963197756447100751516811624716076,212690516020817067208064954489512498992,51026438131742700660027632832554416078606611617535258913511217,25962603507745049944881226211432242,36348613611995264102502930590766899,4991675297235109457012913379126,289791500535351403258168309819045746488,220665883688493256400344882080453662521,28558900509164714043599923620648762,342949585676100679564136958459262441275,121319354978374359577964099074269142554329829447485,1677031148742571843706129654745170036004672,5486522377953713192277177360387315661870831427,36348613544294089822331009730647880,26936258217225494326579274665301835,343615579333458902830439810956124034892,200727544703063131495139386151300011854,1328608593064991692509823165238138918016853,252563705030939839641123597313348867926,2177975976558439760404804139499955360896856,40891873368057206435948964282636122,15701532284778403165832002708422441333038651227,896908659154092586068223442862670747503873595565317661039888308061,3268310416200443119517873313632,3486156429272598746064541980514,271180037251692686023308927341597300579,2674044787859239593324167927652,353595011656118440685056017081438377829,3288098111949878052395382511464,289791906470745565996116862691509180267,20608176068576627000864955311593324,168822178353788191757392843647003924333,20608176067368439159115060080809838,20608176079457697319223757910579055,168822178353788191462172869873396586352,168822178343872581299343827830370244465,168822178343874999741332910642953459570,168822178324069168038586445271788689267,20608176067368439123077460526339956,168822178353779728981435571869367572341,20608176067367701181245925137553270,168822178343882253296250602813900724087,904025729798185958063194807965137242451791734156564344,1382991289050060581033141223826474339145593,12283359695003921661647380155012958908699896550589916212450375412314961234894824169375417896114048,311059554472669970953502654434776848257,25962752094399687247810222055790468,220660528963983539463371422983892342662,29856905399157401416938288668120968,29856945013239396743133605307783049,4991675297235325671585865570187,307095643360067401065305998,337644520323760029755662765191688755087,1137520346589055172069608927736262497563979877304407954,2983764625483357318853965476566567692900245,307100366303098983944165270,19447632862235581270642834838750124726285899671,36348544258338844324355649970149272,29856974723795764439373782738966426,8141586158628819130934744450660123121291832237798641997723,3169277632975053031883506980765,25962603507745049926866827702441887,233951997744300468484768184950334724000,3169263123504034410500541159329,66695873811487286320617426540375675696233709014824008359712674,310731423910927149884643235,40891804031323239249041300438947748,4753990806593047253876044765095,25962603507745050016921226989836200,11330123517623202208156931598945993977303734185,38944762046103104066183100967589803,289791906470754029510015992413751482284,4475894228336155312252432039184714474482054268152245266467503365789613,21696115886713367581569410883856090192613504910596813965334450,980516218044207988565208045491,26936278030309866492907713909135285,13069882286583705788446617876437745104887852863778017351638,8478225339785099284374141139946206138076393467560333693303850975135340841207883840464008039733207,310731423478581585657075672,20609037850156662087422207643228121,307102136325647616044308442,16459332959769405722538126490351524874828224478,334986064332213172322938486457334896607,307103908510236331661465568,307099775862982121600980961,229802647553899601861062539361134257326746984529571153985019788375516138215394,28052081000231884992805485761857209146331419009957414044255602060419176419,1069691426925276478632840239076,2177975977126149143183106119928233918470117,1481077686832242582297137764856648096290790,180795615781165130528824955840820844519,265866208135380777285984715885200807912,180795615781165135399341860848539015145,180795615781165130381827477201077147626,180795615781165130381827477201077934059,3763492480380742175149576853484,180795615781165133038158619416132884461,180795615781165135399702148816849508334,180795615781165130528878979239771379695,265866208145285504607391823870806202352,180795615781165130528878939657352779761,180795615781165130528878979240308381682,1481077684479304749297151660751033544742899,265866207828353509080889492815659669492,2177975977045296821475761882531316109940725,1481077684479304748087930711245628895598582,1481077684479304789194360003107633001404407,2177975976558271400560494183321110229555192,2177975976558271400560494489565884890748921,289791906470745566143690815281185593338,44461547699371888759146344299927547,1481077684479304749292576597932206823938044,1481077684479304769848595464308954040309757,180795615781165130528878963847145592830,3486190283032686928780483106815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43280178877373190806979912131814402240815407652696454004305821473028786872849853585629003118030162919852834689077252102293271666263737426441575588537435134165973444306222637441125445691594786076043525135049964768884580032761912416208515165238634963062332605517649316752506754921318431660467853185191893837695433738338241415833804752405515770292019091374149424418415707561264704805860661627560744282005567327925848272386336425597710296077023346941060728331940424906055902208726169478044138204196362414597516457487388263977627193128479847947836894451678543541436306935552928138132794619701150924562444854719209709391703011628598119844455262906395232426752427497921783841681972153457947691242380458433285680058822503767577671615921650107512451120182659078943070006066649962201193689656167216806433037133680532807362744657060683739451384556025275944365202186415077761656361995278008233470720590128962178802947314313570588575048696067479019958042824722790803718993405397017175299520989655743331749165077659043487406284025606537642040404406124975854306698640967948868580657316397812398697800833634010489186226665119965315015286384830882460046816313494439073329906848687519050342584731582872048629058001491177143001626934138003141133358217372226224289110910060709510545430769816783979058254009199436636761936464159443018254739575297663723902004295385934099849071488205112042348064875172123589560010892960608477123826666856105100738686764684275372757315394780482716896236152750587767176067591362813735499582732940920928049383662273760303947309112434238899387788762651663146619315174958454548297169412736047473991461927308401386773555690059422984440280215859240737272840936261492967271312990188500308061111517830660362228664435952051092343173950999641684631689221555262585853101841544131176842381177107946932996760963663484820566003426645421077810730176558386466573051653344626487644805130711264522195648260683970568820997109240900569618844586963701193413789895724128536150371669139417858812321180047734547034767604752225035166479249667588481837190853490599712038793483784743709491052092487057882387374182292123664761749031673455151201694793017247688430837855035280818444612622841067961176558801129175846274962567554216160729069297665237543047568845096027370938277217813443185968515280107066035148623801881416507013058667194790802314147736637720015434343499649672735443305680437132256727378879445976725336603153299982070359511970370645238717069712446165284942530047559045489717309547630319157135125890684173204744771444594189166255805914306495342500625663322893545949109679758675959411458408195247995867476881521623578610496221217240103469376419863021139814154676240829308538958276721483926698663578471530795007211301493674676704723606455920050088270236817617531351941043945635970291963118100969845249237023778440570038877897574154006912737540142584388833598023923412436630883415844300333662249005530093790826189099859352703113803975210595336064506898612917696157801939997508033919636903170979238541238860488417327649489582634849116174610760558132238062012120059020873100482604641630671986980452935597422053271958993028642229414648464543726629595868263853565304777041953264943684128587142621752573219178134617547846637760919177935777812579347729831129698374343895905945770512115280478478691947030175301383333245980878985514666017279391070313069673864506998234549739302282680164595633717350062986099990182776733085249911661111740261820788454770861276196026146703806460386438249380261530530285153886265008051338384133534876084943957056137043928529874299563713451527686715728304554098880667854819911454188781615311206150187064307585884070619992083591077213183517219815431734938757695801160106712242101391969587798084296133287850867292395330212956893557603906226662)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4991675296792387603641930651649,11329464629925234794331211850185091446994999299,4460688102808745235149595802857950492928088069,760341120219373518709685990846736519116872301961746438,15701532284778240906555173642831264095823861769,66690577303360200516638482261790904947753847081882024176359435,307100366086899813547776014,669741501215052879916647627000404743657488,28558900523671823842948875721414675,6890860276409131859471107772111296903333606669466462165016,139213606577682076026877718164925830325994923628571,121319355462937779869471894168205012327970356959263,16459332959769405722513947974247493455422003235,168822178442911411219633093709824006180,4475894228336155276334567800140446351199366220506645356078262772668453,2608864558515307046496344386132501516791612055331424989740124286626133299668555814,307103908510306700405643303,12972589758671787959412908022800076551358986411636363991084,46029370997585934746850622232141138386807893418493406499318176170145378367420711306487059312487080071397304575368800424269875,334986064332213170994989147505012119605,2765985240126113954361425273305159337646134,28558900489820129916229593095510071,30830500677841897014108343892351032,303082807254484882779267789745174091833,204715715527669489230079178401102567482,20608839766454406722777650705668155,170161792300235685547916077430778271804,1287150349333705002767855647148400325290038533092186174,170161792854836449482557498496041031743,20771703161648535594710174112094273,170161792300224804034947925058045024322,168832158973174973033452199710103115845,168827615366786036211611548270871910470,170161792617151962825190186850931644487,170161792300228430812406762348499376202,168822178353788191757392843639487633484,2221528797671473092243369270112294766647379,20609394367216569864181315249510484,28558900523671823951052871851022421,200722352237837496736763782364832143451,319035328145097603719424473507422935136,200727545039833596032168967220389943393,307103317637965220652390498,11330145279740460148913507429269400848244349027,168829724965197218974504329679434324070,6228813244119153518723571763990166960690552828405149964399,168825992159932977289641647120147552370,5070913132336666471737549822067,310731423910997518628821108,307103908510372671103309941,307100366303112178083698806,4714346501600092768025738385528,20608195960244572075518173006796921,307104203189646202951800954,2744207168643302652971407589272222521235579,168822178918339627212551459005925431420,20608195960244572039478378723547261,343626045086539456030560903396578105470,356253711046496156823147070469241378943,353595255054926325077339456348680689792,351601413061248951267983745758260172929,348942957069679119522176131637699483778,356918325044291887705864444377319970947,351601413061152224214249216136198592644,348942957069582392468441602015637903493,354259869052722055960056830256759281798,343626045086442728976826373774516525191,346284501078012560722633987895077214344,168822179037201213796971707679280240778,6228813206115516428318190507457458707338423374938097653899,875459449191891856979416335178045903511075991331867236383810754700,168822341306323533999850955709540112525,334986064332230098318061331511068465294,2902096847279968426410979438385129897171088,417987085534133487847637211233862638628526844593030972478517778577,34015230206426757539109921583113947483507799857838766892163940033660819602,20608195960244571913355597045569683,20608195960244571949401987861616788,168822178442924711617564414644201724053,2880318775797028364749323463509496731637910,20608176151999740110312221243644055,2744207168643302652971407535167454341634200,168822178442925920395665954895064504473,168822341306323534147226719123111712923,2744207168643302652970964867352880840841372,20874880575547171551743081870359819932884408477,20608176152002101293577846396033182,1382991290672851436657850356955725205182623,2613538739745424575543157350299834286741664,20608710943309770149683607255816353,11329464645880271367343191649681206351823444130,760307501042462914639459527770323053570053829772286115,417983469433201189500738309209327491455913356622196792773176301732,2613538739745424575543009776347244610328742,1383074375049546552006281293523749727246503,417983469899142690917182318765521688584947288761849536179060447400,2902096847279968426412012474067656141543593,2983764622400658860618617227624164947269802,20608176118145094740594132438522027,168822178918339627212479394814817245356,168825992159932983782949604261438167213,1383022527774171005567774797343361301059759,1595444615061487522339042396309241771952341799705614512,2896652339551280122075861096601759134062769,2744207168643302649344630436679706728077490,2814984561349040183077550967537661593589939,8478221253777267206093351883160131662267189917072369243436593682878319594634676003030467078101173,168822178918339627212551434815595649206,168822341306396070434579630990285904055,319035328145090348983644942440251398328,168822178918339627212461380416308254905,20608176152002101293575647372777658,20608176137492630274954264406956219,168822341306362220511522323987220568252,3298179350409077466809254385854,10544335661741711382668956549456555803940999987762474424511,4489249103952239705490360787337537592640481570618461444976180710152394,121681340772424271646952551760632232412459051358412,760307502113160066226156353838544343637126606863046861,51023372733545067077726821124252029456413295524510847123691726,417983469850057935182691926622460972989450019379888495639469856979,20608710943299438747900067704969428,20609394405905148075365978385357013,20339662682807068562215608246691031833748183254,2744205839009490293165354445438215123769560,26936159154215434277492537510369497,364227619707866253091483887967830153434,168822178918339627212461380416307763419,168832158973174973033434185309714585820,168822179037201213796971720873956776157,271182714410918124272408408377535502558,343798405829896234627114702243395238328669533090489757753908608473894617159908,20608354416571813961219041644517605,168828832142977017508632364917365151975,168828832172687578894311466485787072744,20608354416571813961179459225917673,168825992318389304531473313592840034538,20608354416571813961219042181519595,168823639380556304545369207978288486636,20608671370334500128080759590754541,1287149617869164478341844928245829848423286092329392366,168828751290655310164394967999556622575,20608354416571813907195642693982449,7405778778505445925232180579520370222270463176902200137970,168823639380555095324419702573639342323,1383045793077655771786008547381577221347573,20608354416576684424100650412153078,20608354416571666909717002950285559,20608354416571666909717002951071992,1383022528828856267482584420665419450554617,168823639380596201753711564577745148154,168828264265234394897002002568337430779,10544329669585667348322283056657047297394652865368667101436,6147414198648956346052011416057543047412733571842980879545299020290301,20608354416574323240859218006022398,1383045793158508087451970493742538407581951,168823639380556299970306389151567681792,20608354416576684784388618722646273,168823639380576855989172765898784053506,20608354416571813961203649018730755,168823639380555095324419702567196662020,168828832172687577565857524239651215624,168826235865795940937318631181648402697,168828832142977016623008327265543493898,168832158973174974066469839248656636171,877104952866354936372876839440129977738026702559471947078116153617,43162067047017856339699247370836242,168822341306362220511594396975226198291,8141376650546379177017126190791409834591580829625416587543,2373978623799004117017057022099366553983257,1383022527611782966049514387902368578312477,92813070812446681102408591106073463004767216474401,168826154864909335930858261658084972834,20608661482531844561178090206140707,3288119874385482498208415914276,3486190283032686908975314671911,168822178997587138443230054005027019048,168823639380556299527746704954421025067,19797880133432277628952412336822574,5001584849780512965636925626673,168823639380576856432200868437105580340,5397725662351834653604645378358,28558900523671823951035279395002681,37971137020589300609477045115296058,1882543288761963417619165157363229174754560101541688269183831485407836888062269755,307092986236221281773492540,36664408835248551948159162307660655202126579214719224344081459831610906944,20608651522178586121360400470972738,6012486114953395830307641718599399952138039085582557784763450012735817,686091008240752857456913592584882796730701,3451291175346832272511659371647846322994683333501932940207391810459984,105464627487692934836000157299251268680362300440429781463406931,20608176152002101293591040535337301,29856974738307891825163979291400534,11329731466472138997314280485519353474469763415,38944762012251852897356971795585368,183030372793423018894231615510879550162728545160436504644732847028638958754342617332586842,543067527999869334508511982645774845606340755350862803582928918875,13069882286583705788426678888474645712190588517107785374044,2613537408164580138876085439894966060849502,13069882297180395736371962336514520817151763975161382017378,1383057094111788195597219964451046793156963,3424120585413776923993557555572159635526955453063480105154765534632293,220007841478542279850506846790506060134,3424120583002953027797056903297408457420938742599909955331592732907880,1677031148742571843706129690780564124735849,1383003253805764834847949062640567208679787,780531672905078689597000239276145431465247008100406109762426073318940503396890885513417383864291394955994007799412812283401394851841174925318525,1383009236792287333564871468559577639164294,8478221253777267287619126325235154667342420503940849668807290998219489002493504341273079164541367,168830211624147979058735847855746455994,303082807343622610384487195272924109243,3424311486442182810067600102061088365751946492931828643881874868279744,168823639380556299970540613720418294211,10544335661743718466079682594864288593653831229036463299012,168832158656241770056581505556802312645,20609037816302606725262097200191947,307089739609251114752678348,60668139753527208995662769420108976800096092753740681877854670,168822178759844615819835263152668580303,307098003750571934491089361,369121520557116629053919763186377238173439398906278123374256794240423203445204,168826154864909334602512438811173591510,1499433556518470207716432511244422925807128047098863276859916375308299518478619127023197592028,1499433556518470207716432511244422925807128048195212642980502502341688551992761673479998249438,993820391912247329457184387429629571944299688925501919,482184602079651576656630825921912335052504252505580805131483789408811725461984,50359617115335464459141946250836441629313427850766268592215447549158791650,6228439048539856234840736164900355426563493060235902425572,52619768462864043536674347266295665801335517845989,20608839745897501655933276559776230,26106495774431579867711672745482009811614557271867224408387016720221867777163200502250,154208865999145605657357600560555235821,1882430199284805954098151349160313797300493339243811081302000909759523076607941102,92816416403396543911404813743596606928921666820595,24770910889312834165826956456708841723400254057951638241331147872772546747202626394617,92815613549338165932276914228732748514691194493434,41966041912363251635527974536732210381625879039156222285414942260694424059,37078760484187058052609312118741501,23907781844114608225150749546836660295327357438,101444192836139696162671030631302046829065326597806864370244095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3932707799551281252037408579952067564042215855782221354615058205641130638741527197072256319591939988508431388681345929174521560377490184567516266368009837168372699963211196851921021267388183292549556471187268568376290184832508947931775729628345381607507939949579715973405330825591240367087866024831989984134750867402135557249957115515387140953154247983724849995713701278459981603966240153881945532433658173882456856137554888362525514550943213351887284776763791713076292180899563121389588285461143617361651012063079904624374418471882850427010323124218639652828890570849167986386811850429970709191145595422856679327566967893981534018657265925582778048045585487475569538542583122461182823340175909358668584149228683383729724354378904991066404163125874998189346239004505473278359876505686752663542978338856331995183596846253857741289257013991260281940069816360873170702537036723675818426292062908761477238420557450132361762763686117612736929851713513624697497528987023196153540797926397703548723691607730814064792316066164743164937588421998797823051088400968479744147887235340824562383256030782551435361602425667995598103468240909308785610592434086524724278253297924118463143526118387314707113870683238933430370148314093110165725501683519515511090855949449743617069019053116187772029866746384479175688127247292544692885117001987746883829213642795036903221107818177545570703400555438882820357662791306860381370492595036231403313210871427288854133551301772646625838072488368828074169971891219910550372723703031591616846668095586686349526447650526989131708210172614759768502510170538580484185820044241799899265901101019326356124152256976302244771351853512986168556272362594929181360771280449579002418396713278734510801063152424897018500681479400706941436310260772481530481972089064724370207318452347893026115845417261040402345125311137215348697890294086152317402681016608903682583168282976517542710988787199820058521756851645187780911775381141100225569233498227699128376345607460508851223767950385608050091755674775322620136152149745550971761559898941623722381685692673678583326476583664465448236606571371738578610779756768736445572306657496149019823995060294086478220046566537280818245856757326188805820210549286302663945851583050024569107452821124669291858532393253378452359535762533754911437449646120557409253942923470166600207371056946495130924355307982753276845578755814517952580811991986175999032071151747363749111271574478359909903086772749920899492770327851188992446072174070474664939468225866961012272508796290158607813057339694846355246317501336127315025729636849594794049733772901449416574435066999479422125610819049016418463752398994774638348133807259015413154262867322555235373082216375458061604851702815588871330730793162997721916820440963530912512845864013984300802516437357934654161655938923462835309892308316037115149700833991224023743574048740832488152560084021176566803779031150991838892887872360272671761053860828459930307385648966816542302587225444054512350027618809104402299472948957101340840417774722234281235775104793743620052641927935018045809879835759402635870825680386421965060979309286405430685829053653116880211756658426491383294674738149853064502787923383801341230720443998812159849375117746938200323570626651981378123277886424462125055660409160748413685815098517375709701852668280181724634935781682076226243113086275663755711384917835036846809132900000176456678942658673660296516422615601271525970020544177432217298311552875573878561299988979450732180836088268138770607410581136000618621559214553167788520671625862663041581846452842155411511198964447938543460175448410455929607840684391537202508485575285369841147053375653332501620486639088284846818888304860611571721540796396728390865282126254716015632644971849261349922780683122044738896055172165758698646554699022313613112474795360970926481251903833412035611383579008711799449228529797589948467617046468366099883827310630832572525747186750772852611934872639859588873123908845119917306956973503783788206)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [168823639380556299970306422137990257153,28050395835709660561355223495157988647127202139416739984827144795871877634,2248326416552882041053756660227,417993111993295871671351723244404500169139276976819382959218989575,307103758792420780135455241,6973024273538446964299935843731255176772740004663859337528463175499531881986873489895844974829259480117647894,8165896549966855137409512398095473835904171112937800407578,103905490894827804424317650466350834717875524943065026474058681461288833029632025971563998801515616801,168823639380555095324725953948860520996,168822341306323534147406871908595014181,20608354416571666909712603830000168,12283278174768739180524027299869638061977464102913640695017321824380344355647310154207097218243342,66895024531341801114484588513595275588766860070900858772069198,168828264314727815737929151013708372830,168828264037396596937746303391256550240,90988825596769627426243488336297905479417022126949,1383041141509916498475608465327266862996385,38182514128550851132681859540847603234091839792310077887087224240069591256339647754262914217648624897963029797868,2727365085383122245863858211370104478567035737848894425669444193657566840820767740,418008579507569729549814553252935955006129689541622766675180198911]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 55622481539808151460392508983929044263107373153588042007670201200034348115463845829167279163894527738966656841205008646697197239175474480846669535195354122006955289515844946876426238685545424060220091007188371660127138898138412404062789867650795314985047374471983189258603144894916257037988715813718468691619629698413517863100336458390242136204501073315117630957783004943078662320007992089157246441217855451961352831525390593825198631319518277907601811113955947428070398918770984272086500849735265534615303541828401073115457485838952807248885795537737845259599636946181397009735272989033608782702781540014881643214412862108268214321466498872079644470171333764190628850391293206061893258528021131835290012394478634028926165206134821846513557431815596609260595482539593860111743133784536244311608200560460755811295634762946729806097800124226387327445334528093650735876649363635591246046854531049018040404978771390082261905303606713056750574164262553947152005145664465009528201465994822346012932627116930907213266430048586023472463082507819393951728687728753051435104883694214147954375804057029505905158445860491706555425296357866375169043464886461040767129724522286887126823457980615292255616660807502523342117680962592396593241711022702418036406965941657896716719920228671818665388111570306316572102780830688167947966421869903844251824669555513823452787571025656959864706066456964440338276475830386057178040702356186776044751342767022837554476211923742569441002636577208774260745589921481287640702208984541460225143867327699299793694058417377107756638616723747695432175057553603921983398594055683328578035152627592119479381207561766430352061751298400354846098459377035476437663519452260801812588247948090914691686249568164046375021424968451794108492869883465353386768335907859710175773234853196554019982763046543634056913231891056244166679456964780181722052038169443867091016453265498830824448423368968308919874670324321299787829050539648948022715289034416795603502824036912486249751281696124476863409722024762570375529206597850042497804804154009039766933278635984486729121585267017008710511152868248243848288916119679552249343190849429805515249811141590757881224195007545597274883465163486272414752916833902339920091648478560705318028451316439997653090403489375017884767035636481964808962260942726862198772731416872207685200315903755506248908332168633678044884729689630371101101496827195033309063243590913881919281373349532361005645557537234811774886088225826579965477946744547218228214001700629515889343808600115855556781834353191370170646055905216413113274633101455170424820229826099636882737241564199412877295337057686468643020306049958278238388883294148495891584716687819833200118306827087184012552951183332346055339789515295372973467522966236017404033805284366773718966388624953719238384631305857977188957804528952238)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161792854883602312339329456543833261,66292422911420253466660680319911802408224197491255775827434739,307103758792420780135456081,23071653675281710767188875357653997093898273547072276007230600259594170672914710502742,8478221253774656678056896675325485350447561632503557410146661707225426241397269965054004860919128,8478221253774656678056896675325485350447561632503557410146661707225426241397269965054004860919129,6752628889272586431985223812707998003457498037607071326964636521896128287058783148185193571101880200699420091,20609146802171366880559020827516350,92816371774674915973463726443154018558982397828543,168828832142977015145809571317568282048,824295518709942871472645438402031997542387593356319829431886557262034581575230641028987005908801642667457,1034939117892732823195694131498431966228322815422467000586825567171212791522638178697399606722,168822178997587139181568191314117828035,18824324462786328761422470980050372,2373978623799321035714695016862630993632709,2373978623393385635507623064109591597325766,168822178442907784442174249822299889095,3288105365504759704776342019528,20609394405905148201473367168982473,289792312475454695394662446327171521994,3644650234838350151290476469707,168830211683567894970363754192900201932,168822178759844615819835260953108454861,204721720061820352868215544289230986702,204721720061820352868215544292989607375,204721720061820344604002128479174401488,204721720061820348293423014013020806609,1677080330746432341584870682783263109553618,2373978620878366844653783003944016577961427,1677080330746432293219573756853074242182612,1677080330746432293220459254611807829106133,36997412994932088985228958893350358,24502874150370311997626827445575127,168822179037143183881746559992517664216,36997413005813306805476158987312601,13738642069478586845172271741345897167610060250,11330128955492742176685154533340079342742183387,106867608543932111447682658102788806580941893365037535112306140,1287150349333705002767125460587164870407674091378482653,1287150349333950008066367494349954519009559192597339614,996813543697125871265809618908138895984395887809797599,993820391600178478735871341260457360785255917491232224,105464627487692934836000157298764471041623925120696335905922529,51024549803869124959881802153857971212053134396584397333700066,7602099867357083295585325327482725165202920076931985710563,417983469899142690917182318795429643008661554329038098772164451812,4152249781057953801160878965620518521737171811723699970753362915335654,1882535148345477231403372540974503607215372104099591565787464355341444718211309031,183036322817196070277884828032766470435440435436872958601064010657751406064269166630772200,51023814152115904278276026761946122879460171607774321786854889,58860425058551217853592630117376326954706889361457262167926129127101406698,3424209442860494337340117456254749648383027810814112972747127811841515,22480545125525935333103080769307054361429057007,168832076863005829582693676738875399665,3424120580391507003509492234978829283086905650011762023406976330997236,882052316067471101806107149441750756497673589115611656090232626677,6228439048540168537834972018672917453177472995074662047222,28558900489821162933902127735479800,92814899745814746227384633483554322722893718298106,307103758792420780135456251,307090920200847634854845949,86379148509562637279147149509458117853292337349220738355437055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3980556523760310103437433072415317845385556830183175931838334316258746332251315109964578852818127656681840646952236304317971185487592713768739077172007720097265485613577887576106030065846602525208397562191227258960539439707303900044954372084317732751590146622450860809666021135605039686818789104400797017151032121996849134160982975726118558859670583080178266946244272694624045224293117807734070587831204273392329962772105058473970915867599102839737649146789129001570693067337145910508417888283104241707800988049821001495594203313250198615596010207024432283115974973263233969652843309276777524089873185465537006568876854473599621750427850412616897256403752681280732377699320553816382563746002564881152769555563818488214632004099312390474984922842428584290198391227294697305496352549241884318684357065871444010099432843515874684213837350043175579122659012174383618139264989972622342222730219190410669393962258425144504081105557454707125871710638469081334617520248951182089801728087955508063941980576448192866183847197113966951084448870791838026956027078002598179144686486362859771227019424695986921035323302930431246099519278161797860440672246650702987286255635623504207435353089567979718245459209424470804674080391437995102452075161170285843355519231092999773483047047072904151857393956847181089380513768831960555678811932447911747089213229244411074159309457252103702052042172158403328157602780519935986879746910097692532126757288953762335665572720099252401612990091879949623375577898129282932289206171778744518491313884666209868974480785605712537681769270023854972743224048678735846982396004589497298274612986079994401087972393463465917652066580537554340455387493761275355142418604416256546371500421396553601562453842181401979944159862681772964015298308081761779315866519627757137341233666915602433027141966496005122313963369191273303057321612915220281061289125477619110336761334678176068444861525131868276467397654291486458011337002225471386614513909797993779416987848230287929196371412147999646368244357801836845390656344457565135347318821817527716663280014603341261119115219253568936145400840430820789484621694569925642327583154922176109248197523202261230765053341105147114225139900653886743824419597097537062114162716151951932263746327411291205822927949447243827126710607875405605429036476022201762976703383345734566678445274040619739710001857667411611358653929104254276300971785451292213721891677505376704798987159072723934432188186028292188476868021094093240581277466843449941653281445665222524352563457847010283234236808406152495930516754287418500054738953729177861329839700911694582066278717488880294346344171151595491149715723581198415334105628835585100670977890479945630668659914741399734475251321043016623927475790816459846523413818445516103601554802895319699415166557642251314931278931406954845850845857317801666211564370245625970007737301318099528390221561043067005940852732027671685312090658874281777964524687638991559308295599053788945572073488017145534986136050556382806448577228862274874151778802508162318011188328071232620038972085848256413933)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1882430197407301783285924334606382912119921791952430788902296378743326600775966211,4660951431707867610651654346517678123836097089014948927161700035296302241005462870105228448604447639429291665,31875743185512867234126354423820438049499161550336958762861772530451591255480246541986,307103908005771600743112355,307100366230909448509202084,307100366086776668247301797,303084592264996000708870578924295560870,303084592264996000708834550127276596903,307100366086734873920544425,307098003408192809157795499,307100366339140975101157039,307103908150027526307323568,307103908005903542138445489,307103908005907940184956594,307101546678511734867893939,307101251638697344618471092,307101251350306426884202166,307100070758723105753341623,2515756519311833917467180408504,750420791603067341575082334275777845336436864081521355390850637497,303084592264994792519623562994049621693,24978217690749444344268517688142536109497720510,303084592264995998936866233137473265344,2744205839009609171681475619230527856582337,3054543353178562740073737436379884078505666,2744205839009628965422886755569110377307843,303084592433371562825387193423324520132,307098594983131015152934597,307096232646968075723480774,303084592265006882073147864003897466568,2482868981214209553226514737650473059491529,20874880575547171551679005555257170853647097546,168826235994547751717951324226631245515,307098003750571933954219724,303084592264995999232014138316289220301,319035490691580148676016214251745320655,168830779789156774627119493291257896656,45058024420547503267130360832588706134116557264445717749928830855212179153,303084592264994783665348642753166450386,13757044946469004767318260172465185621600560725304824569556,2482868979834847171306850364480537812541142,127616273308297364616019966694464724695,126335341539640235991676924871803973163717014611088471456874299421601601653814463058517720,372204448214187183493388151736771026649,168830374032016304810516399943858790106,760349891013496713358724892109760946943967327053684443,307099185567231137059970780,18198791155046485347331016418439311770893688541,1383074375049269231674602753784011968224990,20874880575547496070290700538415358560155475679,2482868981214209555635069217866582331760353,2482868981214209553217217578637323445477090,2744205839009628965421115706001850605248227,2744207168643302649344630130307388179488484,92816237932106723717680947267029097960464590315237,5618819701853751800152663846696916305465467835683166168280593036370458390249156269044492370286463456624193866760481513191,303084592264995991410576636665466724073,168829724965156104426879510251126038251,2613538739745424575536073674415366086270700,2744205839009490293164173691560367239732973,18198791155043970090847212849924678577006845678,2482868979834847171306555216575358459715312,993820391510964594947815011965779575516186785317560049,3451291175346660630016099581965085874220305091204700976399109490745074,3424311486442182810065041894332820669398785441828241652283318372409075,168830779789147101301038343080007442164,2613537408164580138869001782024896369860341,1383072382261495318110684283108068267171575,170161792854883602311978979906453511928,8478221253774656678056896675514213204841319042420595587028203307961669108405107953859797073370958,1287149616531119766429520613363139366801217404167167868,13804921733678120276565635070790551017437952116352938521178308113659436948,100622011561272323177813159344086097019450635140130192671172476110793871408800406593785991971735707566,100622011561282769697722607082887072899231017982438091731301025413923442426065703193001356458637500340,43567834089803192414043163668357069,824322312631543655784467827404077345203054287278629372610994310089562084121745457769990574129556725276668,3424255530246809553610204564451680651300397273232282254240061643333631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12310481744475446747217946527637924391999919527658697276414291541172635601123256444163864247527232592731274570928883339460065275988082167033362225354455592489006059850315935913518802553852328871654266495193846864197977121572233361713478747303968479026892363193606197073830944179843408121229506864006020970436294691811204551082151706474078306228140050544988171172734230182627138241896614250301269223039453013937012984510147533221346490818528033111434885314209059185362059843653194961308613623228699909585611017464638852356510159668265846712728370479947210919800603554381937722328126521902240272091446569822102198147128734185153047447790912450618953985133403696225048820593118598574630749858151331449409743230037476532402660610611016007150056084415502483699617676583552340706479269932878348889191164136366547517868656085776951178210753356160674687635934171323128626629204698866380632984188365689916811175920426975906128766458541090971445697514799740182872085217934072313822309331753639979160577795112550601938327871273740498725174178023511321906036028014655693113564510630341961701796509729383478342263589825438188638553047800396321328020417045310727454882707937719230406032625222023713540162116045906734450623790037660315461566494283899835607977357622653809968180285131194273969425456093865551933437006000381587308191871328224772499484258646092230806375312135014947421663795169825814140489758400297364969137001106064563161956923706759333962816651502665278159067513929834797313449013175501377495559891977785042138234899612203465748782060192076573414048053277109974930754241350298109825435583351756481074011496553751044408768145514619709268886499260173406459841351399355530209080286544698523757658940124940161997170975375624195508879083388071862568561496132310473024951791067586500180455297989915389282626892518624947125392284201655632408911162852854631229895007926747555583546559625021668438312956094999772991084309493452914813219457910735316568338331112270961595213525043050604648874207408595694313017284106350893056083965719697355041329132055435192753078410660900878266100819477403713934475475069586132415601208581844412284069159550382101678522761676684963604791167419059304099480868623497567592113302287036296890575007949929964787317296840325367648457068770791623179811110020431160688466420088018333256670844053346236099478553703697307284803335317744463861456569584821604563977076642014396905180781852430541282902700928546874115052093341506580943981243641922505661052532187203399627060890060360778417987190715651364082866001814483012188722444231645649948836637821579238976549459009027805781921775216957429421917210985420032513514928718459158301343818577527783579987597571941130688318637351051715934632226991851900354896434842423635735224518560112718525271363610162706514999328386780783146571636367955910890897445511033863284716354189948799643335395295906092336930870780555575605759494282388010811968432462356370817124330268527198026204476042897229825146660930563411589139450088250501285730068771763531877924903010270472516275724147417747206091876730759956382380919653265305110565801018486680476910)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [110354703344505121833757359745663355884479228190783,303084592264995990082248828217066692699,11330123517623202188348680125828695306307444846,16876708003264511321536723452797214,15220659608210320075076057178881161091571035731819658898487945660729867423798491512731210943472013,11329720546195726057877620832534420081968423340,126335341539601336092604647211942273450512736627888844535417216572701739696706653494813110,150935921313871859600544027812792439762484500319782371754201084465605103751160098978998605930580812223,1254394860893444801751685331634958438682388356651039604130389219188672539134729218079194774730567507714499,496993401694575479922276206525300274371449100309191818129072202188,126335341539601336092604647211942273450512736627888844536958679702579266648926644592550349,1034939119167624095154374447813732053860371258583942348092958870263506632129211395919916933600,168827615198392336370211229518084743649,1034939117892488260351348156745086378501017515186271535199341274578556353249877733343605400045,92816549630694336121144476468976583563630072635887,2562385145275783325130572432974361201813910719735423448516980251991979301281792763433135904030977588532004021048436695551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19882135130288862373813950585847989467141855126372211828885145906330909962449351156194826106993086075289899478428928562705698503282798206803697987147455190221072735234371771675272353742789420642939649553756653348691778541280438457951983605136804775583647293726792491451231579410441433363990101349382197230248546273550020548355293394043655705588589235641160789983319421752217830406204258632048214482501698077393603109130937909174892630557705206185755156436959139208268870542867545695695253253077888232393718725315760176667207469543129964863558294581398925197267784619404960364869502619481010920443635088260431458084793596274397940570422994982185794768238399739642322191794182798901427673779815901283858161391674495743343972829195699798984879324045460901965868619982922057497308381768643521986669726746475625509358715402593116732950587445973971702761738758133780427523280013373544168216653813554199662260517115678695222667150589470570573329789619216376470324217364888000250013593705545456732585446340803605501684792032353774053622941056932828120747207979395383323591604484368412975425965390184283769250369151848697756009097903376249415987505624792356567557666066440347923566328356426202928425029475862945420041239518381010836543039786567397383452301336883953531274621511782266580390996828083005636413621435091350271816486473606806878529882261332252780324753896355714299172330025073148928700416294634037633546194391130901081031748317944625880973610285232518974026306110269954448011465847904680165999666623539188218112746677299689855103530557407019169978859826017796143258283006811863973902434473826814592481777163092065713868530894690849876958504520082066230201042403204199318518325742291701335815671314237819550982215940321549098199277978871980046822667965548861158430074451566704862575533788270067979584029604408807647813489586579038224641768119210466541794189848978739503171244809108967215157431721832184550242209369083885144471513672783883869371479964223445363577548496122396907240708928744436667691340806920134790837275612163227167006558901411966670709290465499280554051395194764893322736818014562943711025527597454298966933780610870362579527787963163823350412876431512371500285957081038776460654292129316844406315597175124528338673005972830699644762721476157863169525818353732107910949280367795357159550649522872774376467815674058714832002463877597696883599859966920948893648790695298742141100767445023970975969133010119326159898186656518756711015457333165758799693213561248693432307248368496646585682515247737877539508443647591263422811315868371990027870273517091397134657476752276160445582239822883489572120993618075263474440097392457725684828908599681872378763411127910839838878177447916373105613497763155506528602448818448980666438889518029912082634624387795666896952059810784390097239457228222536604286074083910524880393)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15421794621533366222241778224114047052064543045396587467652758790123720060099157402299,2613538739745424582796712267928235168703166,1382992619981877805442374016214715251335871,568963797815901802967096938654049752410709495651698681174978741027339854283873218595879460336044332917445,229790830402507082264557309309949536187787859055597499403506634061549563650766,307093723763539117212082895,875475115072167010579584990800247427316892825760860527772941001426,1906892468666661644130130146890566062056814162095530925363488943535838413605174851968833463007,2053565039104716012614952719456649923667336601539851215947688149855361154383748850753836851946,127330170315497062324727948324874093819068895100929120298859999544150336884582365983711982,168822179037201218519518352126205534960,20157072278408529434947663303840276670234506052477013242174562674750292698672050316068,18536228730727627097899634821651149408798773072664062722029936044837541845689030114021245600197466353244567659129234392778054112097968977,8478221253775263828798244100055724574612172183940858652903689989928702375509531441800798372209555,1662374547667505008104585940733597994476120861992449189931741113461300378231275321614790304688,312791155337332025089954563296188530005447787564675344888453519991728319307817275803982445216151270994775247123751870,568963797081472921654715620102170162151836663552586086001146974784007603226927913032721330786392313275344,568963797081472921654412063246470152117177752727299213760666985644512313559727630628998024522131373663231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21328061477433746469372878157516218085927861153947493426856061929869763487459218967056520509701396682168014807699049941263395659839826862165123437824944728623028069090904077943158467650350661515369084965658813044921176519932933338223138953434582400589804584814123920209442312886126160586844791628624740644430946179093970294665673965320932771443578041850947912126047512626411620329447542070849384783063632414454195834890073736261076496785291493653754883777909862087677040350397320599436764599003011402561771056552692958513288610501606107852106118134074801456517465140093745441524797690897011492475540627775846721528091688567555957455985253498684916596122478065480155473956275428722873597625261406077770847811482060371588554251375871072429102027423147108322224702223890804761781684589815982072200664903238896036748168788679566376262403579826883384569552152409591049342891764622211160619345800096279396075208509106666935825481318840591112492253788186313961878631472178888494683528368836303588982698721913189711278100366052117458257091003563192989553950074233094414815156845800697272662597305382053430744329783582448634216294338215857015722148664558115188003964162865911351229201377572713113978320732106319549346859302700433111558149231833617386039928043702145240566066770863221470698709213760421536575776843562326753821153263159503229452477702796430320691988529660649196145875846348294695647524726178126741262172786954872929993954026528496260316923922949894428300383169427594665382661929346285997228604405746158805581462464802084267899508448269549432245282180416969198621490483780555179514261240771290081863203834711229976436592633961428202689142715624876815772968030455622071759637774533679312431029167281921633878011698377223543766163991831068232961209983381483561778495929193639527558269910456579578767041744437043458847818481868738812835424319026260155211553236208896058875843744589953426493483463524858445255204869658679914452488909833695588931954998708919874709578678876231645451386598361198038515274536093674510380300289177488034386169914835185605067133993460681493453623923773476353185015517573268635915518662563492372285387503789423651530064158077733622373889881441811497987294258328124782804485381854375006498745776191268737412051961280499703444202933706588679381666826518122703988828916537232387281365667793384194668068188227231738564658334798819598079935045013832150066656541028552047358028091141892321786381457172935984413396956669330808369093628683711272084640928003157349252807903926970800389359370292831843197560037343822049595812307495272898551212932180266735037102176470852637972960575018987447660363956468484794582536544163064672562505662583684750534382603121287573722283322536232811526436843898693537147404495480502975739768801528817813717627022366154609327055286913610207106925252214080940933572)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [226799553438378274235297470127151069066479393290677823712495369578925005238078932244342014,15421794621533366222241778223770753084768442263345709598287481310075930465066807305679,307103758792420780135458256,2460448022623368056700158386529835395827214332042431868345680052137054557886850513,371894615992552161729102429539257722049356720003107656667237722614676497202418711153908091656651617701543381336958426,1508721305061561455946729469555027139149769862812018162,20991059131031533011421846395843074893246094625861018179232117162811315838218978335566906027016059007113291666909429147739647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 518300902647302670559430981712688685157637172309084388898683421627661963032302380244113670366159327524428551486354163610259492284066969091847837057531700067232782582289320166160383505894507431840971161265883232293412832792739734097111972462182995051863488689553582726963700565492175091983383726666010994938575390576877177557533741562095661690313969822490336350441323496984668140245311876830589299080470671364072923075956156807044275306942988958762493351538589452066842005495171978467875704385536916870803354539950806542566182972413197680942692485389680588144840623504869253987307747954375978495888323756320396420549119213594801846942333559866946401886084828549690051693876885646418438553598406275737978060959192576228467084011287338299635818651993622349749394043820461513363152680335533632923624823189704161723684828178591563602530951468178615399603208816660619890630127752402320376094708195488790700596615776403941998276575022441919813019866910249492164068586880776775650555255358203877347518583536953531334155247261459197899798985545719241547920449922462616408201373217050094195663139426914620166543510641124900034421475040068344951846085909892984536784607175801561470148600856557975292868272794025573838837525421780404517427519183638272814642034152244628362575776067363560224678564678588687733453626245631369695070274924751121330926381578239154491601091714219854391891640271622792245988856583217246842557577186064967186323064335409255592827269648739155547730485804312021340208011946198237701053039144419171170117331250216157727772008955516364807588838585802460540152504454882960590671152996037323041010964462596041369234831813234779305451830160319364605115816911341697125384764502317561527512441023871969486010680589427015906165900742229908946242654342019430869650493018941416354622094537401402892715874447955758080506226294912479962956004354757088877995959214049447254655689117699373721580400612388866416571837443856358676718808626845650495726111557837721807700285842936590617120358375981219665489751621101306035566555634976202871756680869417907036491213035984833847288747647344049352297293842230522212273463953456411854643941331950386448026165880501382047797957688949256447101196499349509232908535623976736431766330814243294386956937970731436047619094942402951774923704268583651506370728047576832782239754260052077001156621992313113661387124724835142734235059880856367811168815046775978442279236946946693337118114658335531467043211131893918102023195152807794723951160548168822370051295111525159706783225296176220971143360650375141639119583609356137025024382102318414112602969843151523837043841118224330869165791081307941681378624064778149110311272784791228070062055358842121111462611198226622881651453880053406909307412580286740974383725314772013248969346374)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15421794621533366222241778223770753084037245386216156633466414864601629728194533893919,171007021674882429351681262320331082119351038650152,2515756519311833917463959185197,15421794621533366222241778223770753084037245386216154686186720978849821240033600972706,824295518709942871472645401346753196355398054016946214089088250392493250354524340703668060296205828204543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 652591659175661568354863232266715830229772185879161389555008565175177076664400470010632375384803649105165602142561932914780397558746632622453008566951557566279584708808155512553984205914833831087935497043978969371787165843641025914665985246045150525300149886004779028469961046959462177391470219571663109340340952432476269944807969859046849021035732047707651163137792237545749884779139931947915881211374437684969292879637983485322818183957821297804986903530893003720432788098497903610370984839153028048717439231082390791244606354192635728402586227730258217299473735029976492776799212449707472932129386717062559855015092814826594768529515374234895952019844200560911647652034430024389558886102453062056250931687572363518146870285627753978382904100419298962212800481915709556769774206129227860816882880374132445124839862821977283681993915260815146549378083139026175984100152015561502050336336773770866408766694146194374529128540026260444673844924021543634899738307439207865954833641179710869193758903967739906156498086699088733792450626003834980418987814314845369095002972782549539561433967580881127888872562988107862851716939184216832924042871537324620143271841827773535506654958063053857282794170353360929486571758646632063661423499905803333314466230105425402508702799879726302083205574865266874137071353663440167996020031152039677476725206504113649415230539586394736983934497598795824268395067155189355947041913119570883892370956747344097005295167311195837262347537652982465084815955768952199771894957847775801613752359141795176855529536539958653229545671771867877678047834229290558448113905518864797808622644677511402635255529135637233910307058783926846222159424497599473364486726288517828812339979159647243671141508069927128351160462904335067680032703589407484160804075538533949956089588357675028957137833190751444902339378566188579314912177048847367658639995354941683558418232571618620168553569481455011578176375122486899538683932667842508091678354193200958669917546275654329448995940913316696057911356578395694473280898902016657562954794998037626347227869326345284733791618219411691381156981552638911796936362787973636673872623375299965216039064103871666490772267029422468833169248163393767719679699343009090257394219841018210818535488643947448930892450853809120629725444710836666803265764877290881730513815305922646969634663929432000513165268151204455154664071840542498038021569498102211363842913261997667363145181942426720293681210580588836896344728027221666390935489119763860926787703479003972023814754082204249180961766890194984034171080125594108207134949477753289105793258203774764119687810518615806013745812507187723228383787325173016027800627684006806083977360502430324033994513675938466789453435142082973641722681770106450927593275074877725798709806564359855796476923085539564512669009130552684417908845)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1882543288761397243925998318331390757328765305934589195091152463238490372784105688]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 217 s12 10240 (Replay.Compact.unpack 217 10240 43913939929397106228835876364436944253352513245918835469298076051127319563206940908736212435611017299935862050489209683014814168330999909691769397449441459232830036494872358171305370661338690104715115969233125877791327340919953834062375180752030901362866268637252277832116467176225803140252604994807417149867090601460148913216735363233797017318503774314758435932375350216310813772539487407191388753846145365744136083433904179977868790402058387582958610970044018479003725947673275384982641014871152606011588746998707973999964832061937000453483840535202859889581051930445065193749013161704200804957525143600493418381858375008646724855176504066213713931144871063528301621399526127509506892711536819550434087458149638322068432422063645893436619459302885340378151844600491563686049498373026429449605796256312691706128073682363234715016884430769043268654771597863481539786216680659850906922756271331326465882022215336701229052459359867007386236037516488605907726461316660077254625569289868229419282344490831042843408801172976729286859271721156537409526438303918092900840946395115364117409719207020318223353884072417019276216615845951874685147962664011876536168)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845871561260605580061102029536076163260877923155976 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10456
  rw [show get s13 10456 = 32566525313674753300090599845871561260605580061102029536076163260877923155976 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845871561260605580061102029536076163260877923155976)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b52 : f 52 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845871561260605580061102029536076163260877923155976 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845871561260605580061102029536076163260877923155976 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=72 ∨ z.val=99 ∨ z.val=105 ∨ z.val=113 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b52,b56,b61,b63,b65,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = true := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b49 b52 b56 b61 b63 b65 b76 b77 b86 b91 b113 b125 b127
