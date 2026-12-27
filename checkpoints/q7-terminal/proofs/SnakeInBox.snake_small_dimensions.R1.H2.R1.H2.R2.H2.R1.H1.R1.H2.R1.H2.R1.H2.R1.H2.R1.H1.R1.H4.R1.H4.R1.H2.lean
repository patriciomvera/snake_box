import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4276485) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 44532435656717)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720028971017)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 4325653))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 84114854322199) (leaf 84114854322197)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 84116465000473)) (.fork (leaf 84118612484121) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 85214231765019)) (.fork (leaf 85216110813211) (.fork (leaf 85218258313243) (leaf 85218258542619))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 18144022454287) (leaf 34636831121435)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010083873) (leaf 4227361)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 57727112241161) (leaf 31338833158153))) (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4243755) (leaf 4292907))) (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4374829)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 96210421899303))) (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4358453))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 772530199529286403885239795736)) (.fork (leaf 4358457) (leaf 34638576115739))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 35738356146207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4260159)) (.fork (leaf 4292927) (leaf 4325695))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 70922862583841) (.fork (leaf 35738222010401) (leaf 70922862567481))))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 56630151012359) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4243787))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 63227757764691)))) (.fork (.fork (leaf 48934106603603) (leaf 64327403610181)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118203339137095) (leaf 65427317907479)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 4325725) (.fork (leaf 4391261) (leaf 53332690034775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 53332689936415))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 70925010329633) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751244899)) (.fork (leaf 124802288115811) (leaf 124801482776611))) (.fork (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 55531981545509)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4260207)) (.fork (leaf 4391279) (leaf 70926084186193))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183091) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 921101138278652443468940214356) (leaf 4243829)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 4391285)) (.fork (leaf 926053502972490749277473783862) (leaf 926053502972490749277473914934))) (.fork (.fork (leaf 4211063) (leaf 4391287)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4235779) (leaf 70926889590897))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 950815326183454880137596371008)) (.fork (leaf 4227457) (.fork (leaf 4358529) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4505991)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 88520954880137) (leaf 119310501748873)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 113809185431687)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 79724190703633) (leaf 990414902064898750246649168008)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 88520954929289) (leaf 101715631349897)) (.fork (leaf 88520954814489) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4522397) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 88521223381137) (leaf 106113677893785)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4555173)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 105015642808487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4489647)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 4571573) (leaf 135802505322675)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 141303955857593) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 141300197744829))) (.fork (.fork (leaf 141300197728417) (leaf 141300197630113)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 131405666967751)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 4587987))) (.fork (.fork (leaf 121510330671189) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))) (.fork (.fork (leaf 135804653068375) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509769)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4456927) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4506089)) (.fork (leaf 131407546245347) (.fork (leaf 138004481728715) (leaf 139104127639725)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 141304224751861))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 138004481400955)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (.fork (leaf 141303956119745) (leaf 1267728283084220669928156954752)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 99515533533201) (leaf 117107719839761)) (.fork (leaf 137998441078801) (.fork (leaf 117108256710681) (leaf 138000454344751)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 17046855806) (leaf 11677319203)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 14227767331)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 17046683683))) (.fork (.fork (leaf 17046986878) (leaf 109962840309806)) (.fork (leaf 123156980039726) (.fork (leaf 139649654702126) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 15033983072) (leaf 17046683715)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17047249022) (leaf 113263120072776)) (.fork (leaf 123158724870216) (leaf 138551887888456))) (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 139651802185806) (.fork (leaf 117661971955796) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 123159664394326)) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2433035) (.fork (leaf 2465803) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 38 0 62 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3743883)))) (.fork (.fork (leaf 3842187) (leaf 4137099)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 26 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 41 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3350563) (.fork (leaf 3350691) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3579939) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3743907)))) (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 22348677166)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 11 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 24764645428)) (.fork (leaf 27448999988) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 22348824640)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 29328146496)) (.fork (leaf 30670323776) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3121219) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3596483))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3842243) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 24764809288)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 41 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34160050248) (leaf 24764858446))) (.fork (.fork (leaf 30133567566) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 27449262164) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30670487636) (leaf 33891713108)) (.fork (leaf 24764923990) (.fork (leaf 30133633110) (leaf 34160164950)))) (.fork (.fork (leaf 18322554976) (leaf 22349086816)) (.fork (leaf 24765005920) (.fork (leaf 27449360480) (leaf 29328408672)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩,⟨(endpointC h 47 0 55 0 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 33891811424)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 27449589884) (leaf 30133944444)) (.fork (leaf 32281428092) (.fork (leaf 17651712126) (leaf 18322800766))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 21544026238)))) (.fork (.fork (leaf 22080897150) (leaf 22349332606)) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 62 0 2 0 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 22 0 (by decide)),⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩,⟨(endpointC h 62 0 38 0 (by decide)),⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691509886) (leaf 24765251710)) (.fork (leaf 25570558078) (leaf 26107428990))) (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 27718041726) (.fork (leaf 27852259454) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 31476138110)) (.fork (leaf 32281444478) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 55 0 (by decide))⟩,⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩,⟨(endpointC h 62 0 13 1 (by decide)),⟨(endpointC h 62 0 14 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4276485) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 44532435656717)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720028971017)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 4325653))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 84114854322199) (leaf 84114854322197)))))) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 84116465000473)) (.fork (leaf 84118612484121) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 85214231765019)) (.fork (leaf 85216110813211) (.fork (leaf 85218258313243) (leaf 85218258542619))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 18144022454287) (leaf 34636831121435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))))) (.fork (.fork (.fork (.fork (leaf 70925010083873) (leaf 4227361)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 57727112241161) (leaf 31338833158153))) (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4243755) (leaf 4292907))) (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4374829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 96210421899303))) (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768374289135386171611070478)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4358453))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 772530199529286403885239795736)) (.fork (leaf 4358457) (leaf 34638576115739))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4260159)) (.fork (leaf 4292927) (leaf 4325695))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 70922862583841) (.fork (leaf 35738222010401) (leaf 70922862567481))))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 56630151012359) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4243787))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 63227757764691)))) (.fork (.fork (leaf 48934106603603) (leaf 64327403610181)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661)))))) (.fork (.fork (.fork (.fork (leaf 118203339137095) (leaf 65427317907479)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 52233044189211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 4325725) (.fork (leaf 4391261) (leaf 53332690034775)))))) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 53332689936415))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 70925010329633) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751244899)) (.fork (leaf 124802288115811) (leaf 124801482776611))) (.fork (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 55531981545509)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4260207)) (.fork (leaf 4391279) (leaf 70926084186193))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183091) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 921101138278652443468940214356) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 4391285)) (.fork (leaf 926053502972490749277473783862) (leaf 926053502972490749277473914934))) (.fork (.fork (leaf 4211063) (leaf 4391287)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4235779) (leaf 70926889590897))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 950815326183454880137596371008)) (.fork (leaf 4227457) (.fork (leaf 4358529) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4505991)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 88520954880137) (leaf 119310501748873)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 113809185431687)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 79724190703633) (leaf 990414902064898750246649168008)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 88520954929289) (leaf 101715631349897)) (.fork (leaf 88520954814489) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4522397) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 88521223381137) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4555173)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 105015642808487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4489647)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 4571573) (leaf 135802505322675)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 141303955857593) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 141300197744829))) (.fork (.fork (leaf 141300197728417) (leaf 141300197630113)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 131405666967751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 4587987))) (.fork (.fork (leaf 121510330671189) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))) (.fork (.fork (leaf 135804653068375) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4456927) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4506089)) (.fork (leaf 131407546245347) (.fork (leaf 138004481728715) (leaf 139104127639725)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 141304224751861))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 138004481400955)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (.fork (leaf 141303956119745) (leaf 1267728283084220669928156954752)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 99515533533201) (leaf 117107719839761)) (.fork (leaf 137998441078801) (.fork (leaf 117108256710681) (leaf 138000454344751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 17046855806) (leaf 11677319203)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 17046683683))) (.fork (.fork (leaf 17046986878) (leaf 109962840309806)) (.fork (leaf 123156980039726) (.fork (leaf 139649654702126) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 15033983072) (leaf 17046683715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17047249022) (leaf 113263120072776)) (.fork (leaf 123158724870216) (leaf 138551887888456))) (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 139651802185806) (.fork (leaf 117661971955796) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 123159664394326)) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2433035) (.fork (leaf 2465803) (leaf 2482187)))))) (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3743883)))) (.fork (.fork (leaf 3842187) (leaf 4137099)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2465827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3350563) (.fork (leaf 3350691) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3579939) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3743907)))) (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 22348677166)))))) (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 24764645428)) (.fork (leaf 27448999988) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 22348824640)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 29328146496)) (.fork (leaf 30670323776) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3121219) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3596483))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3842243) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 24764809288)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34160050248) (leaf 24764858446))) (.fork (.fork (leaf 30133567566) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 27449262164) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30670487636) (leaf 33891713108)) (.fork (leaf 24764923990) (.fork (leaf 30133633110) (leaf 34160164950)))) (.fork (.fork (leaf 18322554976) (leaf 22349086816)) (.fork (leaf 24765005920) (.fork (leaf 27449360480) (leaf 29328408672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 33891811424)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 27449589884) (leaf 30133944444)) (.fork (leaf 32281428092) (.fork (leaf 17651712126) (leaf 18322800766))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 21544026238)))) (.fork (.fork (leaf 22080897150) (leaf 22349332606)) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246)))))) (.fork (.fork (.fork (.fork (leaf 23691509886) (leaf 24765251710)) (.fork (leaf 25570558078) (leaf 26107428990))) (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 27718041726) (.fork (leaf 27852259454) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 31476138110)) (.fork (leaf 32281444478) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559108,36348583872420101510567642270797831,204715715923834479875035254791665913870,2795589178279578608743152335584827031729545696354209435669,38944762041267400733681391961640984,42512821916204311943080085215842329,180786690887057399443871323876139208730,3763488851832612090560235606048,180786690887057399443871356862830219299,32886730854116157514563312765433374896712696565800,244588337056218249979893738302204186667,38944762046103104174287087970193456,180786690877151461277949113996616962099,180781498580257867453707529108882460725,43567269502090665129625028923592759,4753999269073820604872522731579,180786691055414826934773596026428461118,180786691055417244786286724495748370496,3169205089899514502266808700993,271180767299607057586199107654264819780,3644650234838908657026756776009,3644650234838908665822849798221,271179793743935201530920368754601496656,147387617361,42269670743487100654289191162679379,29856974738307892383682901658996820,146314006616,29856826167367962444069992996016217,146311647324,146312695901,142013272160,3644632100508856551023087980641,3288099320137791868688260272226,3288099321908733349556975439971,3268289863133344097525284802660,26854801702185222375792807223038054,2206991148294064896001969964121238533673771585601999573097,26611640623527778859129845882032234,25962752021863400093072131648688237,212686865157322237048527551546085904494,24015492156778941603716304036728945,3624840776063483376198047174773,26936109646286007343011323707789431,43162096766047774152942870219264123,271180036964453118732863071963556089980,24989711368122979023220606944546942,24990355211791360284353322327609471,43242750948432238402841872903016580,180786690857339584946068513693184036997,271180037251692689122488069898568994952,271179793743935201531046476141237637257,29856945013239396743135804331036814,285803329829594543882776625237187825809,29856945013238511299349896722157718,25962722349988821341376621411569817,1644360053834124907879560590187592115753120,2911758290802637286683556647073,2341300877963929563555027474510490168103074,4575694797429831507103958143141,271180767438245461506337321580575330473,289791500535351403257753963260164870315,760349891013496714025773096096321950924712764856275117,271179956122054270383555546618413191342,271179956122054274810828167504234025135,2221506200552036980309000792616955120718002,760341120219373510069379499691123885335545539798700212,180786691213871151963536491380830638262,289791500822561956476607493682885169335,38944762046103104066176506045403321,149533593786,337644439194159096572332202881644892347,311059879228909325849004238567654428860,311059148824479106845913790120268009661,180786690857339584946068533488420163774,41657524977320113908159717963498964063937754140866,42594189297145527381072347183255748,35374632025900666463176820036079814,24015016763624158979734246875467977,4575714140242945341170752360653,1644360048722908113336188652890461175058638,29856974723800339286011030179057871,370210605675735188022168430346980233427,44542568424457712653901311507501269,41945152189828673927506035142103254,3424329589804749168920475707445030308054542324329608958339328795054300,2733473160643470340087429075165,4555904682500627811459051950302,1481023850745188219424541034165966853116130,3268289863133308068728265838819,218009618434841479800169116966624727269,364893693692595524530553202105858855143,26611551472501694331934218119287016,29856974723799453788243500499112169,148460835056,3486193907448872446047302979825,29856945022911245589494672979955957,1101580559825538042718301262144090851154053824177017081,24015571422417713554258430401974524,1644360053834124834132871930343372253204734,1481004571746774251303190768474693575119103,362235237938739197499084771006273753345,42837340469862738669863241236418823,5268800961895575607762986799369,5189572799381311270169442849034,43486615319706200879726026239840525,364229079932416571308440481596694270226,366887535923986403054248095717254959379,45110337178784414483880451213758741,45110475893359959425771834543509782,45434994447018386152554990564086039,138791063832,138790801689,138791850266,138791981339,138792112412,138793423133,41944676733798531495709248820711710,41944914447302065171209562179834143,139867361568,139865723169,139865788706,139867099427,42269195287456958222492404841287972,5159862238438462143571863867685,145238626599,359576781709455861038937973864737476904,359576781947169365753277156885713064233,146312368427,146312433964,362235237701025692784745587985298166061,140938350895,140939399472,42593713841115384949275560861864242,142012092723,142013010228,142013206837,142014452022,42918232394773811676058716882440503,42918707850803954107855503203832120,143087669561,143086883130,143085048123,143084982590,143086752063,143086948672,143087014209,43242988661935772078342186262139202,144158789955,144158724420,144159576389,144160362823,147384471880,147386437961,147386044746,147385913675,147384340813,148459786574,148459655503,148459917648,367552149684165356276360816226419544403,149531955540,149534314837,150607008087,150605697368,150606614873,372869061667305019767976044467540922714,372869061905018524482315227488516510043,42594367514562262008261894023057756,43243404621879115461828206064210269,43243424431337890851080237217976670,168822828084160063169373619486225305951,42270086674409139736314939791774048,41863963074673623860926996015354209,43162037289307330768059620097659234,8762595218031459531729805416698211,8762595218031459531729811590746468,8762664557181212124314915003830629,42269611266746657269405941041074534,43567685481380364176538565123379559,168822178868777292876783065939612930408,42595338120010274713030112283136361,44217594224227918884573400583508330,44542112777886345611356556604084587,44866631331544772338139712624660844,45191149885203199064922868645237101,168827858498169851994921370342022844782,43893095480028267547037878207058287,44866651141003547727387346268787056,44461220852975272587126889360789873,44785739406633699313910045381366130,168829805847190799716883839808651006323,44461240662433752828473741698601332,168829968126274669853997254159465648501,44461379309302662587322272380752246,45435014256477161523720047385776503,44136959851301934857934275641282936,3169281252668908110470863393145,32778889669979767178158737272541562,26936753373896771997326899487871355,37159692081219635016118158491750780,2537314159353602726922352380637617653879165,36672854840490146402280107889758590,30830976061325863755319075576123775,24015492156778498881867332442689920,26936753365434291260024493385879937,3169281252668908119266956415362,3169281252668872081673844429187,2852329916837526664636671988100,4437086614293784211702045217157,4437010451524426632295009489286,4437086614293820249297304686983,3486193907448908483642562449800,30830500677841897104213320446415241,5070913132336882679712627822986,3763492480381300689683561189771,3486156430305742534773857849740,3486193907448908483642564022669,3486193907448908474844321943950,3644650234838872628229737812367,3486193907448908483640414966160,2674044787859293618926168248721,216680227991626147812073671582868935058,4753961791930654664802058637715,4753999269073784576075503767956,4516285765982939033117443494293,4516285765982939033116906623382,3941811461496542637806823084439,3941850147122770305940413682072,3307889435804919377075756274073,3307908778618033211142551572890,3466384448673483194015612342683,4991683760158784831759117455772,4991683760158820860556136419741,2931567749578026538715247284638,2931509719957967308410813944223,3248480404358026903089242706336,3248480404358026903088705835425,2753243933792595895187973280162,216680227991626146631373964474400739747,3684254645279851767947855532452,3704068939906147500669728919973,5031297842006212819711761977766,4991675297235325671585865273767,4991683760158820886948710453672,4991683760158820886944415486377,4991683760158820886948711502250,4516285765982812925730270482859,4516285765982939033117445460396,4575714142308998702820923478445,4516266421989107470946063880622,215350837716757361801984392577199215023,3704068939906147500674023887280,3288099321908733349558586053041,4555885338949590164649665761714,4555904681762703998716461060531,4555904683533645479585176228276,3684259481425906158219733635509,4753999269073820613670764810678,4753999269073820613670763237815,4575714142308998702820921643448,4575714142308998702819847901625,4753999269073820613668615754170,3803107770711970567276613079483,3446574990340905884941785371068,4714380351523042100809141457341,4734189810298395324043813130686,4833208089955706870690890387903,3090043418600422826864724939200,4437086614293820240499064181185,4437086614293820249295157203394,3169281252668908119269104423363,3644650234838908665829292249540,3307908780684086572791647113669,3149471793893482829642153791942,4555904683533591429792578015687,4555904683533645479586786841032,4555904683533645479586788676041,2931567749578026538715785073098,2931567749578026538715784155595,2931567748397308810611199840716,3248480404358026903089244672461,3248461060364195340917863092686,3248480403177309174984658391503,4496476307207549781085215986128,4476666848432160529054062219729,41216362206317068411627154429088210,24014927634359182107612508970029523,3486193907448908468247252177364,25962603507745050016945418124923349,36348613611995264012428742509990358,24015492156778941603716304036172247,26936159182022499016046890506031576,29856974723800339592255804840251865,36348613544294680262278551577203162,29856974723799454148540266781774299,244588337016604171231482734732375265756,305742966938750860027394045238614331869,25962722369331634563314672255537630,4555904684271605314527447880159,41216391921713714539212265485668832,2931530272877618485211369181665,26936278003712760627722096963097058,40891843652658051479112226904379875,40891873368057206489992163032306148,28559851261624356414445016544874981,40891873368057206489992155247579622,2341313509524280540927540774751361975095783,40891873363220765035519318435795432,134470283181828374355261383325572960065053119484393,168823957093254055133703095283208956804547094122986,4549711394572603867728902718383357571207631340,26611551472501989533895802172477933,35374939035030261663501614721929711,354244615838900883189965544579389297137,36997412994932974555177245632369138,38944771949623418457329287430148595,36997412994933269703086823033672180,36997254537398282319101285043016181,37321971167508361692587715123876342,24015403025096113056336511836393975,372202987712335879953086845153663128056,901822876560674160541594666957333660316074006179289670911192928764,24487601269128945234103818266224774041730748925,3288206918668078472369946366462,36347989610424589072672802137444863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1693405897132461574506193767715021532415713946455989007744033411293828457411179159852367032479864145769471956174336788033003873224132589944325076557737233973671903516491524479926062505684583639562544112180149738656676335707626214812836232147426842732047983618541114021368893986310752612140729197430862842914920111897224118264519226054043547934294877505654591794092559408474631836817364116403263861281667023108940750945359982843468319838668577741173411130022425692863315827633315227524120470838032757182843549203607753514776406820337649936090529802095611468671403213355733149583257641765244174236565928494932763986621725700290526335241695547134486490917755444180975822361998859498398424716993261870713143169040508853821802804327829459138892861089756478354255475327159159280740642597979975146003104012503438459229964775910131548593550387756632963554088022385416262203862450098422621165374294713896319243876743737022661303266079177094570446009890170653258688026056190755649105547364344803355602301676601690399960259623383641994677725464221469888957368099668339896428988084936727356526615304583568139765749039258107593811842132813221193971432450785196111961604491412686438402234869700936726490509756643561055033334531411788875789932410114247776380342002218808331202831602868022346130415876928389186250283135964882237710439519886266874427414973853469203657332314075863962659808972303634440963839850096174839850298332465875993327124517923158703376308623499996056709109948751771943222111187862812592250865137815405441083518805030552572022503634423005200452269204103503174993395763667726214987558531826386685245470207271316137328802443757641406692874366549244459621937056217039178457026417811115673513455466934342667353165078899742333603307662091416672101860444386873074966658145017877979345841730073545321813491942360524329570197898499700629097831139871045838462367697206431854332820128933832833832907976140090227028591887981505903640795159275021373542639639398321391347980797402738930877722729977606692586844972928121887407633275660374324283528106887923763882980956080507422759341474449814711966218147588962724785978938994502684547029973670607998455502245893543966277911710320220161982726810586595989965542433847950966060734322512090246256901721531793587186822462198388132249267592716127581971453429360537966800061382580734215989185020822006312258918821439825644182305347352795732723693141238989388727803692454006963766282723391479388729903520662147379638378509998384542771422701949764619347924446045505221067957172754072545314850721932268435032630908992979321857384890486880274409939794525743690117662415909807618635915667715421520451049479990122722993405972835280163535753961561074665290652926179666125560980264415162983674710984864445374514732784434793552760482428116158201843782089801679696175176968796659127227729876065616880538077306277738997737783606747702858314665296513111397059075521853648474049563542383346933191446770263114555710403850555081835070264862936859790663093565410416414914341995156902347985115483726361204311229814448703102785156037881163358079019514740852248486358288882226473059407487425637697763387834432713113854796971812647548104291128225238966778874871638551806931902052607688711228784064843168714055624410735217604893873990018763751158030773044296935015972103861551474668082123563593131535011925693543835149774115509832406848672999420420288618479126509393778751396057924455788096400464441172251913217888231126271292756375495538386954820505441771804348542494843819662815851259515102617876624806544780927356701438232430057909285271293645579785904144113548998353407643974407981468194672339291036796173267884673467476684571980616137671058392640456414685468887265113465276013612813265337402494767321636930669150711816938583012688087088138750301876468598370518135509234454639915626909523348274756076950557574555540106668875204157664607284033504483114715298208523766644076748053431717520094583321461695509052688710141078656958924886369375322093696019169002230757646949547715751778136674287023849181841911533066939066919596789684734956125608076383289151691001282137731111730553528626286946821652167286250788141279432535869365539741969660843641478725666891764354809438914061629239360205169707549024920725327956189324509442535887876761073091709763227313243137927036691839476758303690123519465726084577578509944682710834114520820990126592122954319235521061538393471546961357799184287539423739396841051317858813904338560671029900712739479414)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [7239232804119049745371730425634590856876680098575943128531986326589961,354247131342993247830427383323773178379,265862395022569459069324686621476655629,265862395022569459364706811967606886926,29856974723800339718400574870819343,36997412993724048735567014506140177,37321812696675042520708286523019795,36997244631460116396829827500610072,4516285767311230720409044390426,37321812696675042628810070742700572,3479275619725248328983523385117586881175982622,38944762012251852933385782236811808,29856974733472188510733840984478241,38944762046103104066194100110496290,212690516020761455292052988652118086179,24442999813296436505318398341138542799347356196,25962752094399687247816819930993191,106066052055253374378616006709090222466923001871917217854329386,3054543353746787132507406677828165590520364,38944762046103104012139907586724397,25962752094399687139712835882324528,29856974723799453788188524111499826,26773880095735248403402004212552243,92815524264696251105940103136656757633790423011894,38944762046106646003185838929744439,26936159168723281982628836965651002,28558900489821163060016115469488702,26936109645077081523396694264648255,26611383109028836191610010159288898,8141604095638547892120304075643675190909192072249525736008,5620408538847735341439116704470729969573630538,2068999877609126981555367684919829447742027,29856974723795469219411008811209292,3486193907448872443848279724622,40891873368057206489985562741314127,4516285765982939033116904493648,26286993318060046824709804441834065,24015403003335005581424214561460819,4516285765982921018718397141590,7405832655301804404521746210157450099735246522337804554840,3288099320875715681430851162713,43486476661956663344217073532375642,41216391921715633288841700593537628,37322139533397595678552304642298462,37159860451945310204367207345001056,1377018815630430556330556092219878704823060078260228705,285803329859305104825625751834766807650,1341090720299871455868478214488672755377476238050759268,28558900523671823897003079251268197,3005542694857550762757587873009091034944103,92815613478567410360157761855444102863691320332905,2249160279057516641953476927053424261394648578411091745462470013774589871730071131813796319853,38944732330706457938591391767597678,36997581374121130480728698708562543,372204042546194121397460360335843201649,372203474559489802933572223882201469558,309730732392486684447678929335517909624,4991680133381362016668612301434,37322139518890485843187749662102140,751327671079381300143742187551609514912241527158018685,29856974723799896564089489206973055,180786690887019922300633359198328099457,5031294214637899650934769095302,1644360053834124851057981014944960557257351,3666789717468756055520180534594975302442822852179804280407148453794446,5268825141150053860269454463631,7405832655303098032860191660972618321080153553078332101264,7405832655303098032860191661111268814701209764465127920273,904041075565377917918433631717740013201130757940318867,4991683760158820886940388954775,34887794776707664004217072038154904,37321971167507623768772758745551513,341258444614200906683808091031364788934652587824747163,2931567749430452586125570871965,168821191800840131848027118312841203506587338117792,24015403015424263777570506307539619,29856826164950110498593756398719652,29856826164950110480511187898897061,134470283181828374355261383325572960065057146311334,134471621232004077869323772166306471243085376950953,3248617029061636549418909176498,36348613616830967308897256181633716,36348613616830967416983647238525622,38944762046103104048166506657518264,29856905399157254167244872430817977,36348613544294680244259755021210298,28558900489820572764194761377583804,45191318289781158529746954191278782,4555925234239507208155616023232,4516285765835455165716335203010,41216391921713714629284258033078979,29856974723799896564157659196330693,3248480404210543035688134415046,180786690857339584945564070951157764807,36348613611995263976402144514282185,180786690877151461277949113992590136010,3248480403915305045320213467852,348928272010818129802198241841128772302,40891873363220765053538114991788752,30830530399283615051696364278158034,341258444614200919313745958197302217302307576102359764,40891873363220617479517355325952726,40891804034950016725963358953181911,40891804032532165086738498650346200,88431287059663199562113333663126607758584455467737,1101591521132577405905987367026640840396003506485924571,4437086614293658086717048525535,265862476172014912385984982352971141857,39593640672917150180254835660722915,196739779833637423912041247776539153124,28558870798603771284565122683507429,29939332398731998819752833281168104,2814859607507293618933214021940750292456169,271182714529760371142857923549102609131,446096283949101959950209774,271182714529760371142984030935738749680,353583896776798888393265819896591225586,1030085803425866628615685378805,11683460271360928952060639893885688,24015403025094932410672598896251642,9024219817992744870435958954503109432721344280970614313723,52093929536524157817600,2989209138729742555089802547448706309755650,2337505251030925999026462626565,14274088589428934525289160130143254015496196870,86177518343,3486306342124979206634043609864,271182714559505990934475874395163988747,3054543355125911756185756192463824430764813,354245183993966258135752028319805182735,2814898825899734948486219871193763530478352,29856974723800044570495402229895953,41297402677987046171928926058320659,40891873363220765035455546491966228,26449272401930184010181749831209749,236968727547448260767086522290024252662352056466834517009813836570,7405832655303098032851550218666524904986062293192180732700,289791500574969112473386972039515607839,289791500574969112473386983034631885600,446104400660633770826765089,289791500535351403996074101564446774051,79197344548,7258713083013303670230472422430194903333420135508447859495,180791640716103037802978328794078909225,26611551483382321910427464744833834,180786690877151461277913056608269046572,337644682622696886934710375181049500461,3644641772358171363418626855727,285803329829580036330057194135986017073,148885219146676952447987805693319320370,29856826164950110480566163749704499,121319087369427989526499044688662689905019254313781,289786957275600186021736869247859725111,3054543353746787132508587269448883001824057,36348583901434321181318742463746875,7405832655303098032862185503273322958962461807224272720700,29856945013239396436858044321010493,271179793743946081863423007803809993534,36348613544293647100473241506714431,212686864563104973562573060438513390400,993845963730354090201080174089524756296421469681980225,25962128096455789640779786380907332,29856945013238510993142506262532933,29856974738307892383735678217130823,22068687852419423748623281525494601,92814810542832622876906183526533030314785837617995,29856974738307892383735678217130828,271180037271499730046202059479529034576,30830530399283615249872344632398673,36348613616830967308897254302585682,37322139546697403061859105378800468,25962752021862366931282223063634775,27098388727737259745465289083917145,3644650234838872628229469377371,24015403004544226548935222699987805,13046170502201543743410023302569245081415803335084165370720,24015095995414188626730668753359713,4152127990820226573958276153550868164364326363594021326639509989856099,196731017327609110657202919776675140453,252563705030939839788697532302248219494,212690515396836048714762486215435359079,37321961263987309521768161523143530,3288119872614595078127415235439,24989711416483701102559725712348017,22554663466326436531393935880426354,4991680133381109777697224823669,36348613611995264102518327780742006,24015403004543193405155310282773367,41216391921714895004714603023602552,196730287180676464602305767809564775289,372202663164052316589805480618274984827,40891804034951787901624815785350012,289791906767859638938543304787067802494,24014897915335315691232747059417984,40891873368057206742160748763059074,180786690887050145888953636101090939780,4555904683533627465186666746758,271182714549567412066571908728794911624,29856826167367962083766625080087434,36997412994933269685059215350305675,4437082995780556760633517314957,348267877318712142683245419468543038351,2983764622806425916699480968589982935487377,29856826167367962137818616701555602,351586159847331051444157930458828608403,92816282571700769208152146583911319002184522077078,353583896776796470836774495817057768344,51026487198542791141874726225649425525028707017680995911308185,354245183993957793293813470082250150811,180786691055417244786286724494137725852,28558900489821015504066916299674527,2703702151933648721566110946208,220660610242190476886619678899851105185,196734181413217840965418184187691832226,4328145468409266096091802047397,521084514452082658616742825,4268724344014864689867306308526,162184233775764140360870569237741704112,25962752021862366931282220647486386,40891873363220765539929073771058100,24015403003334267693638067280942006,24015403000916416018380011912860599,2373973971095469731080074268308302556959672,271180037271510610378578591138880164794,36347989616469513300632327317918653,318370714077836973693259138017022383038,22068687851210498055109441380160448,40891804034951787901631408023180225,40891873363218994166102640828257218,3644777174263631533926600152003,36997412994932974555168432090944452,38944762012252443247195142530569158,40891873363218994166107038874833863,40891873363218994166107041290752968,285803330275256584802972368088396665801,29858074032691326201685171250828234,40891804034951640327678826399929292,26449272401929003310474641363014605,24015571384941013146204925986378702,24015403025095965482383921623110607,23853846944154740722340333189534673,36348613544294975410161736666747861,37484250253795317373500194782680022,180786691213873569815211749436199015383,2901971892952276043554826052449351789286360,271179793743935201530920368754333062105,40891873363218994328232227413595098,40891804034950016888066559675470811,40891873368057206489992154441356252,29856974723800044570442618959860701,289792230989302851790598324310127547358,271179956122054274515680266722927711199,27748455833809861944499745350947809,25962603507745050016945418124694498,4991680133381109799686920508389,2896650335486922270927977336381814061732838,271180036964461581656322212317681587175,271180767418438420582623331999615292392,3050580465614582504431130121194,2525822059446141796254522311335577134486967935522488554476,25022819149240489778240582601142671425536988141,14274088589428366390039290654861408511900292079,196734911748343970688016377864874660848,24015571384941455868053897580418034,30830530399281401352353118770598900,25962722349988821197254835191976950,271182714549567412066698020513477563384,34888101777375073651259213396513785,271180036974392908297564157524103140346,33103021987555305858152680596968444,26611551471292030678585444024488957,29856974723799453842299890167157758,24015403025096113056336511299785727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6042284668987566795965305202591726252691762456625233285154269755957240537296183936843672740961600760823484416353304870283947646663872941241646074625183700989124363584641802960517066188268751761344101217129201485506983495741523608177359830990991046264461287152692199927368941312120040472739230884565120010601801000128458509638057195664105885822836529532856787488886847747826153537559934541885386899293921832234977700203961995873464104648703842965516638798739834535594237937029921688387925854695832605720265162290480025829103775602811324771114461051026969283661114447606237584699170003874148108639827234469583395972611737119108699100352347013765634605744943331408375100695971889770783792292465420119127957730603695846324556051220479886079499716935874287575350466479172920239945947856377079849944395401909270577931631554711055781836355553199548585086944666285939158256694009876956381149232693333176775930080501350391005923798637195594580996832839694914185663115511109743422592154502340079635677001368987228430024189740474504096178021543605340149086434699091432656871821860435037151209333570377335630149864084897448266364431811691974986601629171948017986653172299574691953420470166993772519494803708664786464122733002043044741544909046707603978642732522583756193946607674370838569069258992147977104852692813351041448433107704496307563395652275692592325528131902190947581682060589652856825427902084037002623217609816537960900888384602786647108407202638537056813979014603051958835874315701930944043765550809761652753292639529131600682486907000711388849632006907088893643884116627662992808774230781108710639068743958677145025356582248685813531905988526785268445293480771309085872428891362957261408642425061415989683898900908665468875625028629754575269319439906952132441970662878561373448139548825387715428478115276094253090066677666593769799557876082319118619018517457974772301191960964885564864137234524872217828516926071482560004042405244249837898636986882954011495861147343033180502131421117731171923166682233759233385085576022528570242484106929691520745046912590538551697840006855950544482697732786023899007848177613865065777702341868319878317491322017752857480241062838326181969688171673714805436129754811373332349438346240996394192474336366312965705030577667913239348165139769215408590698610727878322530165773955095822540225680321901129340346273167946346403621665616339476528211100744817432053274190839282753221308806036031834535267075365027625145423602289444999413031099031262352209490078456767154736577409641389044840611365915282482821401924626527617323963270660419720280364303546887128268340487545418854818576975581387669018563937920801302602196271622640912218382357600395995279442066980309971145485630683106160961725558464854429605750834233121670722621492751221969072832879041669933056278622701221302994319591945491625105199939167237865870552511184450913932648148968452236209883192413788741981810835447733570463441466974887475925335064592662706010092112362525530531700124354484084683948904539486113532820256559056857794484793259483530366657018834540348496823198829742624535041947137734968099343618274433326954133651156346058084136563854750001927065735805949205223526387088057280944003768101071900845164894067696138908710921722957146202352799572309174539682211677910380286613388063054822625657861154170664558943778717470252641028321933891119470088623834855360439829373453087103837436505619014768131822133605004586602562837196522619965488944752951307538438101745940967752966574558669300911191431969613295716778880118431850506574626283884254097175403169987513721025113680268374691318205584165816459908703400309273946299386074596355712849382299326471102244270000073775467161405413014784138438599434009332227629633871824794286381441298323893749534596333322037889123618995097540081354081100855567063438912887798195248704580589075701562130988964159261906959657300754078707209274208407359625163178756187722816762296573867087702683723838792286401102641869643161619071500004146043132519148096593746)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015403025097441221909818387502080,354244615838900884223001227105633670145,5620277838513471104152997434859958932336874498,4753995645838190659735691203587,29856974723799896546075090159703044,40891804032532165068693313815286789,3383679019506195164679838232448158383390542095068301686511282872751112,44785739436860976929011275919660050,180786691055414826935007816193742738451,13535766957514602855769062437009804349227656935853673878550,36348613616830967290882857672152090,3049095516132774056459739129932759820211227,26936109651121710621469832621757470,271182714648602611815201425556213863455,4536115777825355249546074100777,54455112777958980424746,21905774902143333542426947486848043,32291636405231357677767748917236780,23853123972658047252902510973785133,3288105366537777359709937374257,29856905399156220789225002026439730,4437086614293694133112160031800,2931567749430452586122618049593,24014917728421016149312249308353594,29856945013239396869203608548578363,29856826167367962083711648692474940,23853846944154740722340325673243709,3486190283032686928783437370430,5199430377267353556949168985152,5387812481848380719962680136769,5476886125610784634690838172738,5546266388730122256313482351684,5427397541800995218319548552261,5159845313771883211573554451526,5427395123654208079483262866503,5397655544949697129464526443592,5278660957928441062175480714314,5199490834480320189646515672139,5358043881839388128300522247244,5476883707463961467058070393934,3248480405686318590380841636945,4575714142308980675212971578453,26611719832346299201820073306657878,20609126968539388409911774189392983,20609107159080908168564921851647064,20608869445577374511098800090584153,20608176085500112393617511238833242,92815613549351460159653088423135823519259230671963,35374988619123491063346348387079261,22068687872975737888951016173573214,41657524977319446616675792362226858838780171883615,993848156205877428237179536917616913653569662451258464,1101589333251067489066889213774014814799328132242904161,163707363317855402327695093332853109212567240610914,41657524977319448158416254658033963592196535981155,904032306555553959088324001302066028440681432274408548,528338069369770433664980070,330041766593454182076879975,26773830569670458128924066040616040,26773830569670458164952863059580009,8762595218031459423623622881809514,8762981469831269181649889574098027,42512980422099431470921939364713580,43162017529416284924488251405866093,42269591506855611425834572349281390,45110337235605698947248891143230575,904032306555553959089622243893470187244126433871926386,54640135883517718326744415642749786405822301176392565584401523,883690587417371159796222342816342476807660467417110102733989450868,13046170502201543743410023302569245081415803335084165141621,3288206919405948228712668894327,26611640600556564756721445286188153,180784175838518508550489500568850273403,43242939167307185580800907216589949,28558900509164714061631926932870273,2373971973440353332822661843203198518170776,338308322738069882240441834856015074457,135573312666,24989711405600417246976269611570334,26773880087272767395863820668867743,28558900509164714043613129840006305,388070205934956382462776484,26936159162678652884555691091956902,271180036964489387983281088936362644652,307104498373771494882153646,297767842154864438412470994213272982706,197679426283923579213880692485105255692596450104500,43893184654028370315877685861258421,25962752021863399948941550410044598,108680367090820765001725839969573711194647991529096153405527223,271180036964461581656322210144965104827,12132547385305880571918080419865739451443713212,180786690887057399443330880924664698045,23059569502703561583224357057891538744301950144,2765985240126282349265616979947581249819841,36997412993723163165631924591137986,307098595055344753263908035,7761601303796677939703009779373630984162612426,85079029856422635541937794614219248844,29856974723799454148544664828351693,307092691088311704374088910,40891873368057206489985558176896207,1742360707242513646214793952349526608876754,2613538739745662274538548713157635013481683,2613538739745701888621134155118281042040020,307098004867629581708170453,307100366086913007689274582,307100366303112178082125015,307104498373784689021687001,307100366302975838640280794,307099775863050291858773211,307104498373648349579842780,307104498445846681106126045,307100366303098983942591710,307100366086776668247430367,307104498661913910103643360,307100366086899813549741281,307098004759420045348967650,307099480607159876518810853,307101841790401311341417702,4714380351523042100796253967591,307092691016236518150116584,307092691304484486487872745,307102137334557287205180652,307102137442643678262072557,36672854840491326939714692990801134,36672854840489556052283616873845999,307096824095715345620669680,307100956238586188086514929,2613538739745701888620248441083411248321780,2177975977045039327527820152605235309057271,2613538739745701888620100975307372582278395,319035328422428814844518722590063596796,2482868981214209553226515908608379830277374,337644520363417635294140503757097932031,303084592264994792521082999766599996672,3005542694857550739783865175578043629311233,33515099840064659314351098478502132352986394414282935523527401881305294839221180634370,168831104307700759727837183830066074883,12132988410529487845262913324741374078703899908,92815524346369336078631532366491218702825454736646,372204448045827342873087135775726114055,11330112618615248299582991630437762850043106571,1631362484073490260282625060924153344099692973367104780,17841979203953043300746317296931891835472057615,1439800540796144672116773785118637624886738114880869648,303084592264995999675852910796560798994,2613537410436536851207330267066933975586068,36997413005813306931700094663300373,180786691213895330479568463007444112662,1481004571746467187767210688394810408146199,13202983128245516506623520665225158532456879385,4437010450491282843585693619482,1481004571746467196229691425695015607833883,3288119873500074831258585699613,24487601264475592563566895854087818390076855582,24015403004543193477223899436586272,66696020751470984332238641286424865389959195665997090630243617,13462201165874805119458173988412908959428935806035683579170,116933333969616434252208668891460359412122296522019,23728934877907250036687133182407866278515840293,271179956122074826550266030353585804582,271179956122054274811332581657615799593,117298709003229570717674614004361880059130310399277,171007021723901699623943275811711212730661265085742,1481004569150229626816968326747570483336495,244588336937356663247773416458397586736,29856974723799896546138862640338226,38944762046103104012139896580642100,2482868979834837333078270708015549223671094,29856905399157844138796057965860151,2221512845718281976917255872349210439062842,42918816797990187052371926550353211,40891873363218994112033057020745029,25962722369331634455210688206869830,517857168351631955176849248204006072150705162425013575,159162135173260065524270245921838273148050853044255346891559820988802285878987508404032840,110287305135085601640634493367785817597994180735621033240171849,2482868981214209553225481882133935564395850,99063600460,2482868979834847236598584684810774732215629,5278731084334103081902211601742,346272655497201914977801179488596661583,2482868979834847236598584684806376685704528,12359349148265372008060918864127908967869342491816001705300,33103358707245695955364507380618581,4991683760158784831759117423959,337644520363417637064811762051101103449,12176773144813941229318777977094750233090430300,6670228798411354295501745248249089763760267745608138331485,36348613582981044431769426878960990,6228819238102832830536411898198665575206750208203872376159,29856945013237477957422596354381156,168829806045311986642802978378218902885,20609265639590651898085404767032678,20609265654098647177176492921984359,20609265654097761733460954863506792,20609265654098647285262883978876265,1383075703790833864929293819167651246019946,20609265645636166547960479755933036,168829806045304732054867622475435775341,20609434005480475819603176643237230,168832483372904524527501631934532294000,168832483432325647298643600667748734321,168831023108737704692656118664849134962,20609265654098499603223903245571443,168831104238376118413894083522633012596,38944762012252443301271327436412277,2613538739745424582797893724418202455643510,168831104386928924013997778607467271543,168831104238376111624879770450149119353,16458734020262000240233576893060114972124747135,40891873363220765215667701577127296,168830211743020449517901954486183040387,1676351158447707021379429871965142916111817388424500612,1481023850745009956058883831352976476476805,4575714140242945341170748200326,200602429819953483517206547210033536046878400320906,1383053106914905528616403717160152161752461,168831104119526621087579889357268850063,60630440157329961124952904744257012903781689287921763692648272125762475411,40891873368057206688117553503114645,2373971310124390039708249346692825772103062,51026217428439573146002503855925077927526420495823320274834839,3424311485036062981489887864416223600185320218293290513146367787275672,168821191800840131848027118312841203530778204542363,92813070812445350819796830231078957517401911498141,94017302636255345523074643661781346624582930190436893129840030,877113390002099372499230513931951023849226017807262420306002810273,12132547385307178685761299984929150615064679843,20608710943309769645166087969215909,40891873363218994328232229829514662,307095642855620262333781415,1383058424394796122671637311369066266924457,2297891170954439507351533884844,2765985240126282349267387741277867800401326,44715231907040337171887,2989209139297966947523619344821983505225149,60630440157329960855212733810589108642651999287201582847604499658360755648,231612230582628777330087628647647563644780173278683849503612600974685087634898,40972983157109482426880936254576094,184525911847426505496519913968936331348061865776617,1364971656964818781575837346117995088401741897852655084,8367596836439376917979317664562687697922855125238441202530053327890572965682386062517783912868952817193981428,536903443410130066676443101313389323180647149359630569473878181725056622635712111255091346576818062461218844171867647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1224724297877743507610033527870235099001701829475082096222150853317913242645453001653663411395818948727808068657305250087995936256548248931248675619146693330967151426244668953630852343560218475328235733956178419214700052704431923774254162186043375243221113281023355852783421339462473150601084666451995564573997118901825291120451776605506031605688672665798378681462233748422303045907636715326062703057142732564208707033127072943659504266184620617077513566623840083138639857063988790657513396354745164834298732193190145784744260811238771537565857143337299813123791663844435633940799036500466938974538453491511853105827796019111424941661794146879903636760656639847816161040287224682108415578151658412510237737175960453608828517763831421105416194461153183788408578863996488968860986520929760647985846507223772628779537107823500295348250217342192471742766431411080294040689181623556759492515960236338603690820693039116389839383584469772429300272661304843644432272484563077668707927467953331504823974094070660058270804868306464743785972615939224089985189147492323888916349528314034716323779662350475071299136474377799519435048980474782544164676555065631370916976993402348040785536046243924376211210309659672064367999949453263065773222087663679687054014781695326886278293301057171844434528102622403278321812841806216431805105348000804520875293381883397468967812301773113551658980275798927979074854483656588340368562359745162888616657028629840799184138875916272954549986146434815164395163427560256070541757491612231058064476737092829029371275317063610377021361830218047046282971427646097872848580777527470954217144976089346473811529896757827906611876350834361600444352274792975647228195522960257393223486036404577510591147360193491762113271542902424478414402456482854102779631672350268121494155077563832415933409859690447013015587449308955302603441562017988063222222771811166372733505854624486958207632865658373001043645922390593584175031323310230033740709635874556056652031313464208201050150165012902395558840686454003720676503009217736289822404311642908659642771242475357880775034738227457899662191142483769631019459295400310096231247748383928235296725101809478269643649265348215051248541911905490324535051960997861232912058394392977694486588577852596368323332739177051034309850432368668782244534984072274072122544104212001807846623106301508653048033492393810892574011620342120636169139454322951997688646868288073645518152494830355820383115793060412362496832666291534636859261759279005092780126622015864366889967533813406757051431080824286366301485294295936339646109376626306907211595951470660641474695436014012656835498768229539871096485918424226553109238346384987006958993223632414476104293895929964005925941122252910151958581524132626873516866530020006065917981708155840752233244274109004579482962126250033095088522030023123135673758791467673349759558368354370799170566696134800948495459568426938058864544643808293683862431791327328035576870588650010235348424523683579481242377647176809423480703589336129624998393090590955335981391336643123001281087583464209828904104202816973683326007078064344340954099636855410563061331532872599264650206249886147901150907219707339897764374519564318993087375252259299762527384204526918517786703646098082399773721092794402392203732135516425190107983635086678941667946858543208474684971828093763121442716520032863350063101952435629278915131800276190066065770800424353039163396553600838521692628135767875909121166472326415759378720640130479465118025641029218347179266598456877404818569794827595296442160040109135612224729440781277280625647847842569619360053577171261828780635451448457660738841562087647723224637277736519100475754063618456417232985409223481341591309542175977511979515721838236907944819028723505935303524552956833780251330913633380355445484043769397991793038414653943771379642639844860996303974233356775898302049677720780729016407920352693087191008332978001580296439313917223183505186215427607875297987127139955344615083660663279818075490698249921106910747278223080175046925105910443381164723665573345839228083507152)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20609027921241969256234967634843235,38944762012251705233330202360157810,33184537869307240984085191760746135,1383053769500395024551896667167969570592565,2613537408164639574504195547822571764717366,40891873363218994148061854039775032,2221527468443259419003644089892929213830970,40891804034950016671893775145670459,45600675622578395649855,446104105512724192085251904,36997254528935653899748888864331585,26449361533613012557561542568154946,16458734020264515268927950014475726630477207368,297767842154855974751142071091638736713,696973397598874832531166763820102591813455,5709606073129982311174207805245117869861214034,341258444614200906684619427034428554374291904668997459,36348544258338844324355649970378581,271180037251692689122488069902327093078,2983764625646537625490406682335682154567512,8478221264718499905441101186417663128329799034950179150587160243754884801906324961382829310187353,886073374391272416028104251736627341067103102266775386,2482868979834847236598584991055549393409885,37484250250169572950358640015120222,20874880581528697532775208168853780319121872736,289791500822561956476607513468725761889,22068687843956943137421666868926307,4549891079613723179094607308748396762977376101,1611692276397286535750744740925413649848166,156516148918575805440650935431929666707079108430791426832789190325993444841324,3049098839770651175770613121571226483300209,250678596064788164569245844633730057951394000880167109872942427146593449228789825399035778,1643335103256201796808859129444935175675504619952674691,107677697782156332955455546982673157297491663838976164132886405,8478221264718499831325115829833710094974967903780130728944376127166678075966963632988037597730694,204715715834702797636837746145348458375,3479275619725654016804185228305548730739824520,20609394405902195605414496171595758,568963797815901824352603284642714151049130971282069702609178468828856884742956444129773332404631603615740,13757044946469004767326903318899759094787140334551602436093,6228813206115516428318190507457496184481535252021555566591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 80675108902634677311807770869814037408368031680047915547085678973384756785278525419403696112471811780053222892249798258047197296847352320709405032465921344036291233404352551096410935037937703266348398457942145323676746345822707197598504695863146561023129576322362997207272153531991624163108144215236327628317482361233603977461308068445120357000361568692076310753415120653999544957078554514293952745921963027129901907118379016047554900855798491145997086190417760623791451978993011654886916383644433312324861413603005120212317535769964173647312645032156672275934947700868871545320057441009687923155509747701433988599698863110417624615818407232042436507975783342975989302060416021988792313030780168193912018990686276035454626969268449653911364550672564308756226367239440947066306977348066806516325793950148888098642127144407813800184514349319897865604031932244132600658719723918794085171695221330390632650418466821735505910227804474265708816722141493308757582210512854461957221042046268685239999370404545754401727114193851540853901251449475579378153218324013802521414736682532879525863667518212389368008705457136106471416599806779721589059331039062951554362725767142224731030231208553517804060658947964228086818842197853540836415420503880128644195004883013733011620309027059648440757782938201078052850486839600253432867488947562224324478696342794042931388711131250562052608377010023099141014053219410965025266242168261565347512014165348210621885605896580786021129422881244486285301004520128430366394313840147421415058260577333114609363882201592803706195786348867508930145337409759103589698121487062879985375167650790950697318765206173155169155426093142287159577258781646519822481198572026735335183659767774575931198632639195481140995871016545613519296101160446383034725509086331988375413612483075160656156295450796866349644539864909021998545011126968119942571828300961171831516967357952216149109246658097809226341994660193912908267795344652698095262994176022390955141328836461160253126902917668291726668785759886130625944195982330549841261723504207856851253175176046020658585059110895243176311810930909011628994786059639939763595656199465522486199679747608334514268237956228594689465192528070084906240077096589667071786405383374565508408618415364502950230809466617238624651680168908458036596214500435767528928089950902358780229414530977009633213992806296210322996935337443938655239535268376421780130495418084794239659693392039304200836565900536764816545894459607478848477221803130011779355220186198344588074279834190839971649104047330110888284186642509623770038029657094556481596464623509510324277210263716022740512536192833746931140416438702088724054932795021279925745091151878543649471977140644374281362485899637998744456537360125946566803934899548594766712987705692780708373560879744543724369082695649584087073446989185010333039368729799161840303357095836736349938143244719411435681468944316359069560814280302232772659166797318715202192794735468956652215896439931012749197820)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [555406625929409567760572181243700776638467,69453588600573953168042393144862567266739620517830774244284481058210068849213865112255965831222106164,903433027549153624433834893395517005641511876388971995606656227383,5709557043886606175105469755225593674362624121,20608968437255940721986828655663328,607250643410785783384560724960754212277073987560577100694132201704,168827858666559922401756901316455504151,372204448214187186445011422085890054540,311059554472671179879322269065293732291,350926332983410195683655685715863607749,69453588600573953168175794679908657111829843693286392501259372785246231828473197886125055011499121095,16459561602929737028334818359003538579423074764,14317644713116546094325340235775747834618419665,29856945022911246148011396324301266,1104537541719606767881145787784713431365877260693379546,1383040472352114118864104887761115476957661,3424323002562941232604729633088182213538826211986260963453748271159781,4961117296281274794814217251959578505299623371379688761387282021325292,1383073046308318694053454263883782394878446,183527696015009611402809371037094661257305643921307982608021683787086326608046306634078716,267797258415330697531585400777745045299384803767589326532567154489594053433855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 24815656436574907515654208022954409064799924006839339852514990015639328845443423154270153516016495451537096659861428929501578454222035592603464150427028123512670053632832326565822564146658627519757085093119878413141087750629627349179208438760421863354977177560644832555747538735751323099742989765407254418382190304192411803934586705083602101255910646232248005205963940761737753039582866009618290298901306774436832140262902943159310018022500965634578273284972115401626581822552587369122288296350825311852620584836084867117283394040772361534443036194335659422393928655105815418613355160976899631335241044128559569873108880597809506812187469570124912082724445371967528670370965732556707668987820462360960773532311426091288935785152872062847957750751896272439846424759337489668449318070018606781307037284107717187177290928303387946596996995355727083158743375033849534926526143028948069437461210803785101635402624812434514821131293657741982094925435678418889139906947624728963360282373171636158069102251757360937685256419022293196359557452119079126713441214149529233211101943242128062592822280781292269213995687010822843648785866507891160941899943213837626694323989956525564745403070012351358474305998182144523798936690244138466856261980238210791932990983963234092191904424816396892313020974459454114075288263182702336813750466327016476858945315725155109849238358204051998921388704720434636300793239953314284045050631227462805574702526927570805501012770733281466242609294231563416022219823594567791966923964642947619558180471741110385435135360127310710289544158169953111664126910976609917615395634524747740010434678927881827210990914048254350278842807707475264291204550513775689745469846390185452064026682896301207767315098118326801864258026247470046440875615983989139778054991127536414935503047189483447942658977613845450447100596085761947962035212167156353418845235698036545371962588712288657432017125483829248060166251718999390502996892226669469986967934346120338057898052372307699615733836463933452616818521684483874240496015822860595172041200224260240020406790300932904484832305163848873737045512252070191494794329668526017832660990653796633612546992361766392898859902053026711756844818884282394898841661627991669805088960109105796441700190851642632349963394639490627083737996725509456627408138510852440703029110541336484640105812054423339247724745422252669826622330766271059041504720626711694558791272503398246463283530223136966674552491848580703466718740110647918097092260697167124588507022872916821143205395604548569100734912433607968283287444985206907037209251985011467732034355173209206091813258919381636097227074468726889119962320164210438108704658634650873357093026538546514248710592389105288886425847245213105248395194226172374058207443050825851530952353288532422583342478555508412447463176985159009416761504682145583904676882321638612530659793901361771567835853272380490289599147582512171372)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1383066401060845061311529570453636579203687,14274088619337943634302814846143921941471861362,42512980422100169340684887746779769,33103031854804450847416890883316349,2248360270018290800717692246656,15578158362829268591996952490023553,20608195960251656454001572108049026,33103031852386599208192030580415108,126335341702677311637748777038473358052846482428845249516058200755117976424051890316221064,24621405751618486074931022498574361195305704073,36348613544294532688310568200706698,112496207391879945482244676823769701351642450470757402611751565,310731423910997518626855566,28558900489820425154213374682208911,107869958599594211881219277354056643139855546046771128455764624,20771703161648830886774516902992530,180786690877116401986188172019386981012,9024147946090807727622075473780297745745379743803032246936,167498305478698542584103664857034168986,1922010519276003447298290273550874313857697,5620392201970728390627142632929494509331520164,20609424062054540361864514261916327,1030085804606584363324050348713,51026487126696465750934227249569936245476634817918456449899220,25111423198109535113332885581654124277511383157483258131880668,168832401381544980309289177226922203870,134831242885694185532366429172938651289779938892512,3268295909090913988742438034147,2416733410593332912086616513253,2248356640289046589891889732326,446099678294150901181553383,2297891170954313393351990287080,1486422503029045560219577227637093986048745,1034939119228332536936437981499173749487692423430543754160653752982805482733035712766487403242,3248491284247627533779473308395,5358054767337447548324912798445,29856974723800044444341829394275054,63214986371048822653423980493653084968338472901359,4991675295168948019971099368176,4753999269073694484289868012273,303084592264994790749222646035436149490,4991675296792387605841491696371,760349891013496713359049757315645183597843117794269942,4549891071638355204385110300131858758770989815,680639843662081917661165984732756342479609,13462201177202914848537164755415631324323296425754570922747,1592550110132024382740481360176909799977499658362657532,921570136452094758942963858821243611148484526480416497455750093565,700482399175885653210298252424798435242947254214040318,7400923361682936231533274579256213413639495058877302460577148432030463,494488146420560816773208833,5278679097571677947133996210946,4415972265571236923769334239126186433024465667,4549891071638355204385111628441567045143862020,20919482047334391760508899431136128973800413957,499413902772199656649984872204009036619535644562143216862401532144360581700358,11419359161535729140109969975728502133705284360,26692918825629793562404495581158154,29937599234316129165530361137044235,270827720116697672878922508,271844407573464186166708255270979115792,26936109643867417779956117622102803,8762912169371864912962428359252757,92810974248347523759699649386025763366454081723159,8141604095638547892118309990171948469500227379693858659096,8032388858218151860399957738625819,220660853759843020688275519579013651228,343613469487408930241038062815040084766,36541956938209240966662420811063165305217582471967,1069699889406013868998261840674,180781498580257865092398186884493482787,180781417430812412218693969088805608229,3773282345876217279078954277670,108679190134245379374531073476263069138398550638346330757143336,166987892019761322004197919352432537233006940396333,138253991962742876746082888319190014767,11329992833241945787864406443752662893932256048,4753995642296361760984998615857,1287202962679106736687261877935975113250463131167529778,15701532284777997408693951039669331935401220918,1583419743359142987388688670030970116413065863226301242,70713415551496691302927456543074248796921019621995924875746109,4516285765835347066117178301246,168831023039413062492674823270498179904,33103002166009043196203233568365379,28641258184099325020272359155211077,1053683500226353426155939525266719860845367805757889351,271180037271510610378578591142101392200,36347989618887069809970804823989066,44866631352100200764527135483403083,28051797922444214837916164869145319969879858926655715661174132634028481357,6228786308278691303830858555485959812455237087472497597263,372204042496676520563914927684375878480,24015393153007870083274670648597330,180786691055414826935007835987099818836,4040897443360881755720910543702,41657524960963959850114272443703956408225908235095,311059148824475478297567515156626938712,168831104367136389608814541307518524250,2482868979834847243853173791241119096773467,2482868979834817527246568772231096334424924,177735384003760520365056612203318711447033788479850412985051880289,11196291815866810011968004041531986138970037090,26611551471291883068604057329113955,26936109663210968817620531005496164,3466384448673411112218627906406,26936991098281375648866253807164273,28558870798603771284565109798116210,829421885018176231448334187833915222296103708946266840945214102387,546329209269126762632302446688593689638892361587204096438724303735,7185372117009398029274453119819309335642628121213823821926423788100473,121319087369427323371008308165183199401885728611202,180786690857339587454879779502661606276,3248459852176353591022632311686,38944732330706457938608985564257162,38944762046103104012137697557388173,25962445012733952412625945859758991,271179793743935201531046476143653559184,2373975297808347677849115158994580443405202,30830530399282434243902862874024852,4753999269073784576075235335066,3387302585072822131430645242781,36348613582981044305651044321106846,2221504870350406302625161279719902338653088,4437049137593286079607744142242,7401255761236838669217709631937540085706344043218784809294431405906855,180786690877151461277949113994737916841,3763492480381030438511077399470,28558900489820572728165960600427439,25962752060549764190503218990455729,185630155584802529821156445478791077765416031263666,3248480404210452950499029425076,4549891071639085450359005602841166739734109110,3050580465614672569824460446649,271182714648623167095909736406833699771,58310428936445423040154049608007468084591563497910186502351066922830076862,27586176787419967140112839897324480,1101580558531926035166059232197134597403984491910011843,33103358709663842742498945082858436,1481004574424032497437472826938191298206661,40891804034950016707948960175266758,29856826164950110480574959842728904,175401428183101427229613827673078337083423846734795,60520983093097249367830671022130357669730714291075799601345367243836791756,3054543353178562740074770472075605806357454,36348613611995264102502930590768079,289791906777793382988576456890967006160,289791906708468739755433353964437281749,4991675297235109457012913380311,289791500535351403258168309819045747673,40891873363218994148024470375013338,28558900509164714043599923620649947,121319354978374359577964099074269142554329829448669,40891804031323239267119471429131230,332934946894819909901423313547791299771391811939970482047349996480492604595171,28558593477063904921061311638412261,1149506119420514076845771609263837983407211781202418662,180786691055414826935007816193742937064,271180767448148981525418415401665829866,271180767418438420582623332003373390827,180786690857339584946068480707029900268,5486522377953713192277177360387315661870832621,180786691213895330479928768571161877487,36348613544294089822331009730649073,1034939119228332507988415672170124893594946171258566790843157992220856545902048189733230713842,26936258217225494326579274665303028,343615579333458902830439810956124036085,7716754809430413902347297345144869860129151992,319035328422428814843653998476259630073,252563705030939839641123597313348869114,30830530399283615249898735058951163,2983764622400728185260817208937151482698748,271180036964461582246708094695778294781,366887454814187672286943430155610659839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 38969532991305842881705354395455104492599066239743981136492012244319940154251228785506126526055313115301768003772625027878753579945035504451413765919529999286274768229108342080219101652824064749090606518148624174506411601375789785440821880003379103983559494437159401442330100916620492106057633895734145713917598703024295008040694337490620326241342079949620139298870696511988691699018048841546521313437434798426394278184400584801220821783680116278830377811086616945618995329298803596431355552710404283270112075700188991108395231845669528098846355637387588895899444728507564443781686171545662916083879876770409617612149797281569018319407863395022310970137405305328067762273949999723451597549396021524303392547297339805382398367546231124739120380341085131876342082463544931235409321858828510718886983222198360958468982405884572829662179256400043871474170984711288045976858796289246697967838845156343229063869683101547404178053614579204425096899644079554338148090583685353563550643469259928809597921549960951422236515342094110122854790409478286318511854160009062841535289258975335923225066946018754315836614844729891568305376046533296476370351928149743132561182067667621510428295936400461612106181120855880920734608751607802117010657211416773148783396622569995422852815598841616507300677122553330956478488095368275883085120092320880606018414748430134361305764483414888831399265866726241924620288020695711474395897526100588288959948493177708023640503376496885781791107568070124816245734172110017561148532209144750934506432519157469302939911291139197050120450831868461060437224939887447137516255604627425323605057850214159664728709276553618874192282261510939759309495941212960330961046686676389340126863598401396313037043216628862788416783933770488421821842529447624608893225352730889693176520074293388304767429469463606801002040085488475385190875030265735367925810259131235561540221943842556669806316339593561153484690898176647486146235498552119074221216429386289022709531297684599006073647237892168657356596276792432853155348540366140648359458963222317868786130610930209512766769356960211964269446805751602638832086198777070683657703829357617628607628982867795432865795105222232206231218115738408100100761738829102473152824613614503867471151958590150015497238632952714276681452031654517212970680809955991058314593064119621200302502032599132282626441681937545339110656494699590483665263643155422983709077240206354649452250444341111839917250201034816370786717927004340796180171009042457089332118677822181696644410678305908519960673120469484111259450468144912812582169109495993829655746291196921766009748287027479243667849791544785253880488184722052863014616098974005575928951248822732949436692402174070598747261966076108849503355283373422550351608324900556636817833818513098641503772286312840670858625181402881579775893452102582713344405383293008437841251301880964559008960710041552930714442384279942281172281560233428649106516509164894938116664574749112227733512111179949633043770940629369774520646910622077994522280705761731427910296853034529289210981173204819654021157524162216074851242742981758689587461709190560170068692665919132909359734339374575957568745182997538996439383202420086308628109578610700809398376568802029635489088062206914334595040156875126306679974379474603194717532782000367822578559171213381158182427641671711456688357059916293241337803092015230662668307571546213572781508872200250641093145374710120445793872684785813318440003274456788455376189976445917967807931250455908786249336604975777652402121844268314586470735234914955527442962827782596214587971877844074432787152337237918307872901376743477749175714893602737064704142553734324781088113020)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40891873368057206435948964282637313,15701532284778403165832002708422441333038652418,180786690887019920381739585985157635075,3268310416200443119517873314821,13756446315397729483386849054838497709209974359110709091335,28558593468601128945779536491977736,3486156429272598746064541981705,5516518345920857878089835912205,204715715834702797636837746147764378639,353595011656118440685056017081438379025,3288098111949878052395382512660,20608176126606247060095260282723349,3367464108536527704703445376024,289791906470745565996116862691509181467,5278725039999900685954051054620,20608176126606247060095259744934941,20608176068576627000864955311594526,20608176126606247060095260282723359,20608176126606247060095260281805856,20608176126605066342367155697490977,168822178918310611664498928828765445155,168822178918310611221777079857171962916,168822178442917456881874946771604741158,9024147975687509413915300987208977699389098572115434052647,116931460462015124837087018357196946659118077484072,168822178829169256986672783031036812329,168822178997538773736041417450715651114,20608176126606099486142670068522027,20608176126606247060095260282723372,1382991285804379806776614783922358857210926,168822178324069168038586445271788690480,168822178829154749138913592536642133042,1382991289698800541636645597380447056731188,116931460462015124268951768487721664813614481579061,168822178829158375916372436424165858359,116931460707019759465103073185061869434543127698488,957902526111905869538124375541698683758644886910540857,168822178819306840592978487195377867834,20608176126606247060095259744934971,12283359695003921661647379492418321695958423472350070282965780296967374248760033889515439088835651,212686865157322237934061345679131057222,168822178522160127243898474856054987847,29856905399153564458078388388011080,993848156205877428237341806108847068824440280237317195,29856945013239396743133605307784268,4991675297235325671585865571406,307095643360067401065307216,29856826160110717817209132271705170,26286993318060046824709813300206675,337644520323760029755662765191688756308,1137520346589055172069608927736262497563979877304409175,2515536087546064879812092440171549861223512,2983764625483357318853965476566567692901467,307100366303098983944166492,32291161032627871301385623163083871,25962752060549764136460023461878881,29856826167367962119804218192075874,29856974723795764439373782738967652,417983469629372592814486604505022158289126390136952943874947521639,233951997744300468484768184950334725225,25962603507745049890827035566972010,66695873811487286320617426540375675696233709014824008359713899,310731423910927149884644460,4753990806593047253876044766319,38944732330706458010653372845956209,168832483372903315601682017305357589619,25962603507745050016927824059604084,3424120581195049630320086401939529819936626903860734409295422172535926,40891843652659822492663888360479864,38944762046103104120243892710251641,289791906470754029510015992413751483516,4475894228336155312252432039184714474482054268152245266467503365790845,2482868981214209553226515908744719272123518,4991683760158784794366862728319,21696115886713367581569410883856090192613504910596813965335722,980516218044207988565208046763,26936278030309866492907713909136566,1595404420911704179633527630281171876694242875129568517,69453621983530474570529454166500601782815351272675914225553239970053304466986687280524467077071871239,168822178918310611664498937626200546569,877076629774086410166747934271788569830662515753605264844727098663,310731423478581585657077032,20609037850156662087422207643229481,307102136325647616044309802,334986064332213172322938486457334897963,1383022527611693784798218172853185602133292,307103908510236331661466925,4991683760158766782167377419566,307099775862982121600982319,1069691426925276478632840240434,3763492480380742175149576854835,364229079882907434431389871847338548532,33184131783868959159153752777825589,4753995645838190659735422770486,1366734840804053956537292051786639048023351,289791906470745566143690815281185594680,4991683760158568621584748944697,34888101789465955160890588653886778,3486190283032686928780483108155,4753995642296253656997729049916,289791419692917496797961727574533381437,11329464629925234794331211850185091446995000638,3479275619725248328994404160306048305324989760,4460688102808745235149595802857950492928089409,11419359161535729169855591981099876800440966466,21696213849686153918137350046019997587559733114065427449879875,101247788698507840752970481913238579829062753855411125547179332,66690577303360200516638482261790904947753847081882024176360776,29856945013237477849336204760489290,20384264162567628306610576549600668266231766347,669741501215052879916647627000404743658828,121319087723320984968784310167092935301088325770573,134470283023916752339596933928762501584900170456398,246086240658722636803150334241368057837154687018211756587173291616329667812687,901787925658172615753561432047012768406698027111642876317965655376,418004362619582039682807994919200539140098309342470826775886044497,110282352028676482365039390213537206240866393249881081021635922,2009098880077712182611919666799948358327639,54642122084552244132933292561527794663871358173926610583133530,28558900523671823842948875721416027,4242378717164615592477234576032248113652319866927024545116,319035328382785708741382335152538393950,2009173982757548244992445639031478280101215,25962752094399687247799226938989922,121319355462937779869471894168205012327970356960611,16458734042196614940102234032442928634752245094,4475894228336155276334567800140446351199366220506645356078262772669799,307103908510306700405644648,383165177276809993276484897764767451085621018440605038,180786690877151461277913023620504067440,265862476172035466043379814714734517618,334986064332213170847234989357589732723,11330134395357178933311442823592678186934508917,138853985680844425714140805870813036616813454466426,28558900489820129916229593095511419,1480983968469311985519648864726747751652732,36997412994932236667391087615384957,121319355060043456867103959883122723962839407631742,3486190283032686928780482878848,20771703161649568810587267012697473,20608839766454406722777650705669506,170161792300235685547916077430778273155,20771703161649864030550040403451268,170161792854836449777687389276884376965,1287149617869262490963416604776840096980065598876065158,170161792854836449482557498496041033095,168832483729413119445693853415784783240,20771703161648535594710174112095625,170161792894450531182357437881822158219,170161792854836450515701271814878469516,168827615346981413287110740541158923661,170161792894450531034783500685308534158,20608839757990892805670935092731279,168832158973174973033452199710103117200,168827615366786036211611548270871911825,20609156682730503315163572961484178,170161792617151961939764485713530133907,170161792300232058770511305335214382484,170161792854836450515575138034594553237,170161792300228430812406762348499377558,170161792617151962382486343483633114519,168832158973174973033452199708224069016,1355839157786661300630164250172953373449628,219335195448358231547054783704747580829,180782877794034987967816578432097328542,6277859094679656634524377340962860769398362075331701644714,2221528797671473092243369270112294766648747,20609394367216569864181315249511852,168822178829158375916408465216621485485,94212971553158947497508955620218723782811107031075297127505327,289791906777763158809924283651164085680,4536115777825301100790985235889,3288105365504759702577319157171,3654487257295893940274334899638,29856905399157844589162622336114103,8762793323500874074377705727565241,402582038136814802204466620,607245823111484695312389268531483835989235676937799755507999808963,3654492094032694470076228804067,15421794621533476650180030440064635855292573217163868606143696576451374137545133759999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6171537636110582566906773207762288863359294961488483073959740354321913469347525979799981281277120343335661167830988649522471751101991126084973651252861709312130922784153376005989687814136190139660020500057046465170149836609599653455380437631818882083287955127544047677765690985502515864052251914804524167137430515208613317648300668037815987121519842812430988387117099469973399533507262667346457193068268036594099038708292097698194112169641538729393588873798998945714432682299174808108568096415609998185842681904765775265255311992088654278972170282821359694810629296944714843747611761247284188473244056883861210584268914203997227122884325340673076772969525639044759899766393923335742105174259566862099584150334972293204269373221175798450094765950390564793878129923048370418264750450013012802220181888629012254600955146765657246171267139015003708411943614235851928145907848872563090993881992576578910548785662409222825700638245691289848549693439052156621528104957422275214835516391358502899552316206206781976365938240731638981006924691681180981499095630670772657462603584882667936939672045232124936374801010295726490714713534870731062254131746445481133860471437721335896664983702513504447648533328763805327649767026326925095926955324997452837310533810728845471242441337973158421723346172575449681823699493505591327043020462136759871511061256491769734935524329049717365406812755003843484396124229979400832154079391134535352600438702582593586845419576965487388211052482003341465709941392168421456472944144424556451302040583873968214060971542471665672915988758446179992690222394649578833005756487944575267491545776500770672195718239878615894255301312056765257368422683384673398850960156228252923731238961706302718632292768279450837041385142774701759529631115985477315904196687708913748503301771281370617275106108809282257091207186366066775503062219216310340046260910139857011203547988459099282532946167764211338694815493631293702533933418514079704387109562817508822348374431653441789783347903614716022091898653294181808858852433727001033763122396210265117640822249084232638171410014469797753984323057508558791173097401748577871439149130712179736192195914076437938504436189901426108343532981967364953816502892921429819966737836838060652670164966914776519612453472583119177830201830752908583914657118238400924232794815245237751422735008307437743293081729494566983548053189032023539599875833300719225473809984581232612332416179156668297306406614036989691868012737763131567017301394135117983187788970251991479143742645909602380418123302269926878982601368410459423437767135784688738603262949214870716218173261561734658991565715833737769887810276816777187862599382019067044635053537498117821585367966971290757470223494987492796369744864870656895067970969391778598179203470972625255475726832148499295462015560337329855015304053118423372184261540947044028337933525589737760683064776471952661261526430542893250868485126597592649432497491444131925951049956224783441090460660316026096519815059557335782281581430998634421593284912905914693120164414110766447921822533671017930215826363952486471296513611116993720964393275906829194127719330074995662653990150980916242736261917653903588887428221683224760364513666616039297214616839254407532454746966353116420433544531334954466516216764818427323911632342693306026933780551924862029332764730069857932667702273309759939551271606980382936583965824629911651170510705425083909970200043663040758446293024373624603591424904446045875946017326969029148508930406708703554917006424765470268765852732975706173024675713251021159635202554498625754398770772847570401539221021225936056961973335845202330933245563973027442)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [168822178829210360907261529394302262785,1069676919372557115727129189890,1882543288761410723898929497078202619054269191548323764843191835853554968411872771,307095052920141854283800070,319035328145097603719424473507422936600,15701532284778403056886023629779492359094279705,307103317637965220652391962,760339293654575403474138488984760930669114386404875808,5120268714971372010766963154465,1922010520655514317940745961476522332233254,168829724965197218974504329679434325548,92815524346369336078631545665265566302902101122608,6228813244119153518723571763990166960690552828405149965873,220660610143140764863012393888818535987,51025628887282462838000924498400011069980212338255848682757684,20608195960244572075518170858790453,20608176079459025755046030674501174,20608195960244572075509374765768247,5070913132336666471737549823544,310731423910997518628822585,307103908510372671103311418,20608176126610970003109259027684924,307100366303112178083700285,307099775971259828219551294,307099775971068512657874495,307100366302975838641856064,307099775863050291860348481,307099774854175805069991490,310731423947017519554764355,307104203658229471944515140,337644682632591943587376195696091602501,4714342874379803979978128137798,20608195960244572075518173006798407,307104203478081088803184201,307104203478010720059006538,307104203621991767179370059,20608176126609789285381154980240972,2744207168643302652971407589272222521237069,168822178918339627212551459006730739278,168822341306323534147424892899878805071,343626045086539456030560903396578106961,353595255054926325077339456348680691282,351601413061248951267983745758260174419,348942957069679119522176131637699485268,883686971806771585108056235356689086670828086988651975032193523285,356918325044291887705864444377319972438,351601413061152224214249216136198594135,348942957069582392468441602015637904984,354259869052722055960056830256759283289,343626045086442728976826373774516526682,346284501078012560722633987895077215835,307104203621991767179370076,2613538739745424575543158088905566338293341,6228813206115516428318190507457458707338423374938097655394,760307502113160066226074689418498050457677654216777315,334986064332230098318061331511068466789,307104202613185450648378982,168822178442928337952175293374986722919,22658951087114342696417313383865929538234883688,20608176126612298294796551163485801,168832158656251441906094482933015256682,20608176126610527281251490535317099,2902096847279968426410979438385129897172588,3424150204695621532447844034427802735644891916951034044584335169920621,2896652329409956463497373729284106960838254,2744207168643302669894155436573787311447664,170161792300228430369324590213753609841,1383022527611307554760696697567907599621746,1382992619981996608999190803284887173897843,168822341306323533114263102991293750900,2896652329409956463497078617407724090105461,2902096847280285339061036495735504072973942,2880318775797028364749323463509496731639415,168822179037181870983731768423797792376,11329475542890812656981870419023241139878141561,170161792300227221443631076374145277562,2744207168643302652971407535167454341635707,307104203477876579103514236,13535766957514513614671322656525515148651715248865958305405,168822341306323534147280762318640160382,20608176137490859603739949795155583,2744207168643302652970964867352880840842880,168822179037201213796989724276812684929,2744207168643302666267377995748696343322242,51025849566645098075460004171432102654997832833038357515116163,168822179037201219553112465613081058948,92810974313708989005184663060406084701482274365061,766340586314064610730206471066455529685454954794983046,92810974313708989005184663061734394409768647237255,20608710943309770149683607255817864,127616029919377287749315835185279180425,11329464645880271367343191649681206351823445642,760307501042462914639459527770323053570053829772287627,28640000437019411073913061645000332,7185243770265250372906869105723863181196156753656882520368136868437645,11329720547526008808286567759227862068524261006,92813070725333064157483572755443996932935545790095,319035328382785717596936458008040185488,2613538739745424575543009776347244610330257,417983469899142690917182318765521688584947288761849536179060448914,2902096847279968426412012474067656141545107,168822178759844616114947139534465572501,92810974183005333942904753695566376666061112188566,175401428183083481921464366653289968014589962919575,11329720547526008857842857465681987218495544984,168822178829195857192149551333893775001,20608176126610822429156669351272090,92810974313708989735430636955708794009463237484187,2896652339551280122075861096601759134064285,766340586314064612726401372820330381688394762198589087,2744207168643302649344630436679706728079009,2814984561349040183077550967537661593591458,100625282621472133901585280773027858339847684123131240012429856656739763130267078206086395596604808867,2744205839009609158382258333597701045624484,69453588600573953168042393144862567266739620517836764209101893659745371048583541196759922460187532965,168822178918339627212551441412665417382,417983469384161331825736396314764811033331297569042650573452713639,51023372757491771583799633673566599076904552376854944443113128,1382992619981996609000076337079020219047593,168822341306362220511468280791691992746,168829238127938351761133066326330711723,2613537410111780607016584201363643527208620,2613538739745424582797893724418202457218733,319035328145090348983644942440251399854,168822178918339627212425340624172785327,168822341306362220511522323987220569776,421300193063275733026778586404619795069815357611567305664176463538,29939352221485120347076984033091251,3298179350409077466809254387380,168822178829158375916372436419602456248,760307502113160066226156353838544343637126606863048377,3005542693883519678401280489256662230507196,7716673133684469566672841936530766141564985023,168822178829158375916408465221184888512,168822178829197067298614829876007640774,16458734020262000240233578221477892059784388295,417983469850057935182691926622460972989450019379888495639469858510,20609394405905148075365978385358545,2482868979834847236598584991051151346900690,2744205839009490293165354445438215123771092,20608839757990892805670925962878677,20609156682730503170982401571430102,1382991290672752343423759175602940419022551,1382991288968554553234823438590253239213785,18243392610216246188660532149230100561560739549,26936159154215434277492537510371038,168832158973174973033434185309714587359,850776879949215639698441944898645172374622875603055548943090949857,8478221264718499905441101186417663128329799034950179150587150274544916415037278182829877207604962,12359349206360820404413345754521984799793333988055610826467,8478221264718500142583299944441231355803176332743014790972237258616588089915881141084330351763172,555406625929409564133794722399813252521701,168823639380556299970306400148026302188,168828832172687578894311466485787074285,168823639380556299970036177573314305774,168823639380556299970306400148563173103,168823639380556299970306400148563304176,168822178591464214605334802639930793713,1383003253805517246835812161783508806934258,1383003253805517246835812161750522115923699,1383003253805685606681154577151141725085428,1383003253805487529021314358960134396878581,1101573983068170062295881722594515804683486141954137846,1101573983068170062295881415547909213891134283793866488,1383003253805517209358668923785844304813817,60668139753527209709286615109691864003328687085094541973724922,60668139753527209709286615109691725352835066028883155177905915,3424150204695866737724347126519613848175715836837498337934230968966908,60668139753516613019502023307430872860839781955164211515891453,7405778778506739466465651501886319341099595917856000450302,1383003253805507340897646203483254245760767,7405778778506739466465650203643727936940792472854402932480,1383003253805844060588331826918026807353089,1383003253805517239582257244062747067653890,1383003253805507340897646239540638566850307,1383003253805844063006183502176082175729412,1383045128544787517742678813202630687727365,1383003253805507340897646239540642593677062,1383022528828856267482584420665419450556167,92813070812445350819846369595823901000142002855688,168823639380547837489569097744340360969,73925378615660127528759619791677843371913341948235885327195914,10544329669585667348322283056657047297394652865368667102987,1382991287021581874521524824874190039686925,1383003253805507340897646239540640714628878,1383003253805685604263303298262633076530959,1101573981774628830818719963169859744476572555386560273,477679033604721385541591551271265471437345828979152863999379794924273437843218,1383003253805487529023823170206148638318355,3424197927944522468504772693634466669025117662831025982925671994859284,1383003253805517209356750030012631134347029,1383003253805844084766848219195217138589462,1383003253805685604263303298242839719649047,1383003253805487529021314358907353006612248,1383003253805487529021314358907353006612249,168823639380556299970180299358996930330,1383045795674002287176924359182494568750876,1383003253805507340897646203450266480779037,6228579746574764506581421928266178116456385311654182887198,760314079495057817186842822679074494262189543762829087,4974528163847250881204642292473817416882236443974830798656072214224672,1382991288400795651644400243265737643532066,134469480202542764793930567898414403417923463192362,168832158973174974066469839248656637739,13069882286583705788446617876437741476634654493993729105710,7185243773881179638766607157901970089623142328926219180576824092630831,4991675297235109463613203193648,43162067047017856339699247370837809,2482868981214209553225482026268914849554226,1101573981061004992441838411669441548219466671040274227,12873722850775133283110583578911023866824280680309746409269,2816396549173587871499977737803530938118919282516412870201140540101501413243330369,220007841478445552796772317168444481346,51026438095824105625448861354554719879647861308831007867019079,2297891170954205177217217208136,2373978623799004117017057022099366553984842,3424197927944522468504772693634483284618493514485584866196488265506635,168822178918339627212587487803749474125,168826154864909335930858261658084974414,168822178918325122316559590266849763152,3424197927944522468502944969121373871118538570524938312481006812241745,20608176106058788329797192955240275,3424120583003075609473720591566590954575812023204883349710486659768148,5709606070470958778609252674142918364102762327,1382992619981719310429948156245545035800408,20339662682807068502715902197824678901695618907,3486190283032686908975314673502,2482868981214209553226368334653591130611552,168822178829197067003466924696654749537,168822179037201213797097810667869577059,1383003253805517209358078465830505851264868,568963797815901808438259719529541602076899030583802819392388498566569498471033366270329033748236992618343,3186828097464684621242393477083028620595965933961342081535950038257103101079527273,1640406255491621015933338638457535710752404711014866796,168829724915638504922364432193813880685,3005542694289365975941809600739258006445934,124238969236732075198467985150573839489975974502256,5001584849780512965636925628275,1383023193686243073975562672022868437016436,40891804031323239213012503956856693,4991675295168767875983320194934,128983095350493317943826121997978807315475684499321,1383003253805685607892589568290960580026234,36749823655782314680188,19447605662245456303240064565204057785869180797,10691910191454062832873224245886188709114178057336578121598,28558900523671823951035279395004288,37971137020589300609477045115297665,69453588600573953107333990262808533800506435929595808411441642048601475613839918437443849784748253058,307092986236221281773494147,36664408835248551948159162307660655202126579214719224344081459831610908551,11329464643885860891726237737060164219726962569,760352448552066487560456255627473633505824773535866766,33998588155431978111721334023611676822704359545947422796152298306491991656819444817809,8478221264718864407859975074821554445062976036990454667328925726157396659086678125689543770349504,168822178829197067003412881501126696897,105464627487692934836000157299251268680362300440429781463408580,1383073046308249389971553388144559310413766,168822179037201213797097810667869347783,11329464645212898555635014088575381751391002568,2341311511787885936939712423726665669255113,11329731466472138997314280485519353474468847562,168823639548971760623475103722140606411,11329464622616022458930389980579345106479914956,1383073046308249381507744485286440185798605,6752628889272586431990694975488873495307164227142003480172647909042577122755094363344843036703926972321996751,543067527999869334508511982645774845606340755350862803582928920528,227315350190590940788275382416329875410,13069882286583705788426678888474645712190588517107785375699,882041466808037779192435634252589049632784343671380255432742379476,2613537408164580138876085439894966060851158,3424120585413776923993557555572159635526955453063480105154765534633944,1382991289699038226124188390393227688583129,4683695554794051466564952985584434107987894234,8478221264718500142583299944441231355803176332743014434084068233681165697511727714147225556852699,16020937708526053950499599234253140033269452836059318696387322842373148955096248200360990743830492,319035490691580149414894858296334163933,69453588600573953168175803727270150835456922641459512694829092291919589610410520963040233906147270652,13462662131897307060568081295678005835030402269566001225727]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 152609562821297714667675599163882759086122880881100744326454686632748483008974770547708172934307275033326733859709328387904179687940937338188872393810484869365481947070938514563804774174596876770692884172242898360283015990803066060995071367197066071442146096026596780564196313168982405064495593561855733560994083307081178048479002218275434517681101772157327254470580995944441186963853882146604930584842565487164792745355426277230155269965800056904567522763670321770355651074182136760848469490206756029478310992846104303789286788703647118548820380490967190666929928846724796759572511177416665613675992285057757192421103446405721275967200599597868640673688928405771798349278011453124777395646993824856501857425176111068894039682755901857144078560698414345348521080315101221374881703019801876564186167863048384207457303430654673232381461482519762981587729480790054342379189783692004637024966422944988536052350137617359377016069704791034302972517745892090475818835430962318141991266622362705171405768526749529490390857869947787996814826420957120705502710604799465624507829939413577994376077897439685131559038629259466981881647076956975329145793734404623167895578001089564167854114670029526186405628435165983506869132538874309419509409349428273538050896004499746856753372826041914786050932011146429218300824177150921893083315878368779494372777165146895615751319240880265539613741696132176443331722908648780930425724308701234635862806410910657048385566897579623335082221955115521810845313226110637599483880877803199529083925441018386679856095021078207074531711170089352979891539256102339990491892577985813468477259371051710723023176082852188084292828048758826787380551810736584561009587348220822849671049232063446730460965287234813646584626588277676026098963129164800715733741137060265547485005342524535138206127475286277046886181811004545626124880835586684868645282515573196778764087026140010471039703717322139505151382601483281932611846075998267480657240325811428490520257799568340575100326248959907730800951154817592235938909038788266513670045386287692574342537374727719401220576966326956434707026164435160316094621026886616435469938495698057073686812908845324364963092159297646820059960826278484933957956317616531295946992814338412146211684769237481918809266558981245852089537608491559110961154196336406696581263903182403226044198085669210347405016830769653561703505837820666576918166158407940342620391863236926479610690335362808715096903314987631560741575121009951819940014734818518130316195906251165693917582266234789142589411801565425542101728253783219937224398600196446533298138813327733573468336611219931466948028018400153178367359359848500073043488560897252818300232650364881452788619661829077099955553647596373675113712245163294583169920119698288971592981440641368015857264914196368758743949485288330247253041284418521193802197820512645027129398821344183403461008372044853352053043530489459415934194579631960106507551768731496482455159231872406604756658170301165848634446933597046259720634611807878069518739080846179919167941868042953994076554135762600464798208154229725656957662455604943051119229531508464462982908515695702663730622791279567180334885090203594937895758957898170311770789582169845902620452021722812281479607455085149882857699640350250337643853965174789418652750395612811159465939686572901613802542863597631816388588826648842472087202296562439154950969272323243056702971704579262176105653195205823300418404833271741395847788535107821232884614851120037440324597791015062423324271929284148650209625436454710928621171990584339974981840443538215604240006350889067709025507985141005653566391891826779371899955103674806396713997323154886383471522209864608146407101761273401983860540332270943117398939916151977450308896818680207914012779659233569745428881808653846516833778915726473128050634071612056330527138958941212780638808857861870008554881533231381507370205089735681828918250400036632394422674056064739809283807698663037435968751680836922356022789584980311952127930508527564535567115040909679058235031803023224148677925454590817395044438)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [22525135701628028481521897528147339686349381652,27686055507051353497643337306434215351598586473042835479563711641133137949420191227929,6394115464438404625178625960150183374563303490358526851173794392628760603827330134125915208616275107479502911892789758225624226626409018972130353308,11329611667802417836563427513161917790352187565,69453588600573953168116509130219151219770363952031397043531342586178121284048757344755445925199061226,36997413005813306931700097079222507,204632709760559575266820580668938252288659029926125,8631775200236181108091397299852080777097596717728249815279,68545958836959416368583635786561100690224771631888408300767187546229980613984270325641134257025820489656316305650,2765985240126193182518036291205435040899316,20609265654096875280908301063561461,168831347785746478041914672827089690870,168832158656241770056581505556802314487,168832158656240561130761890927627608312,24978217695401985777859347374249598188702146809,4071369939852451036679994990552781293126217858521700457488600556413178,168822178829158375916372436422018375931,92810974411722278598749597050401293471661446734080,20609037816302606725262097200193793,20609394367218046000085551873401091,307089739609251114752680196,307098003750571934491091206,183036322817196070277884828032766323309874893873710400923257781430752114723857524259397900,1499433556518470207716432511244421720554504111907442864204880403003683871673581428238945722637,2744207168643302666269591605037541489516814,993820388254571186013555590194530417098027821336633615,482184602079651576656630825921912335052504252505580805131483789408811725463824,431061143247782244652436252805494094244551559672340753,1056676651475823471237212286649518663648687339266482454,33103021987555305858137285286699290,3424311485839581046473134710166414486587477654920430346331468077146396,168831104169051469424898475055798165792,271179793743935201826572683689021153569,92806900830290883207858380308836152635842001736880761841525026,6228813244119153518723571763792069954642533452227322683684,37078760484187058052609312118743334,101247788698509668388329594577859202241622482788208053198790951,307098741277997544082219305,2373978623799558762514641496387432740200746,22525135723561263947801555607300730722171232561,17363842321789279129428211291660595,1383003253805487529021314358960130370249014,1383023195065625247209342547827774896775479,24130789359246276922518489264956112791582679352,70912369695866436619265991083891563664262830612974156422160699,168832159161389010063418160995292094781,7650978064677809873738545036890444910626753516859197497664,1383003253805517209356750210167612419187010,2814984561348525100879254534791208965873988,86379148653236651907801957102898054333192531464277588279828805,3557364593600909160978377923702099744960428597539360081601694844745084492578660681,188998250718733757418633831727152257035604219029270554884338358158802797298800562297708877,35618426992724137782085110026150223,2248326416552882041053756662096,213864413384143502055424627150266057615197772742533557125717255201500846805820334423843154,1224293355272730529089105608640555560553660951437943127,3424199573449079780731713316818161665466738402449339723060700527042906,19960139371573945726835836705251676,11330134394694511749576077289195407963220910432,271180037132850445646239468687337464161,8165896549966855137409512398095473835904171112937800409445,1496454774608204464511978438566686694120560096914635101026192076153196,1383003253805507340900155014749065333743982,1383003253805507340897646203503045454831983,220672456209309750957338052448183951728,27018388131746829029778294605914483,148883921240841511177659730715110318452,168826803921839410628944242933677203832,3424197924328887378928232630691446389513972604911446040061785409692042,1383073046876473784823811760269486058316173,1499423605318449606997561926253617927487483408807323370623131007062441454878639799630884348323,66895024531341801114484588513108428425173801122112016747667960,8478213092700407916698651644394328585926275896907375104318764296751726893362721257259416441430527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 302615760712675669716225996031106971515966973365976054768124048728710161100167309528908565025121379426110204393262156559190252534471535813954809852772736189278060059460790264256174351534666325556874647469581785859913816550804508952509673173477916267488614790612399278393830159529453059069866072831105846894051632784657045914547970583703438185937533368668359049871437378698831795723621829858087565592015395919933036992514188652316659035906183571736200742314341718061059536103322870826638168580374141464825133638910926969750345149716456901548085072486284014105853585746628136028101968789204605923171721252582387337458538095349348712951048081389200849896453510905784334058202908952191574090998535561370454903635733360974262531503312865800507434202260937133675772951743688441821337182761286918546830152693273269678259383710559822904926923381480704603383404591881678354126183863788291130382370438564664395340126264998041615105874315031452374465887874447611115731309223317465444127778871511797409490486455237043005318054629322155816826281828767830617038691340870874855183970335400146458375370812419734401580050985491949498051449705916391877550219513151374766089261894023491716797092239925263116189137945351104726502375642626988463973004177736184261168112305347071212152833047945391556295790276321993405459661533585509012103819992914547487630909966106741165384477790400892613212358273490643726169800040642244869800534054347931979883069935674441864492098897433829769216114843031411250397398220727554275681191187633299490491176590286299256413898807267963389351725776292394403803102032334837211205214936947415872424705647446891563567418335514857626732568059006307781977299214006798539062789470493489115388080799259840699848307770431538388379103933390262850268535906692533361934429132509198460854728791053817229570618413866244908758958146025708063223919454912543345080481959529223065898974671402088803269391761072568652660437776694450959915750738675364146551733604537102982892160502359291415273930925809206871709201082469045906009416700380597023066865642640841898239803521768533350600568825517744869912717010202382517718640303166347450029466128026558504158508804842513065000324915442115825616073292284981439843027657571611869220524234131813976766462469121697720312016930634090100099112123304603604862112875378507108563716724267564092494058140200759965470977207910287084165970735597921246259237889668492319061445653551263866226133312521347650686742404904948952488097606910435570644180200728032572588267194607552996283992268106830430020962575213803353733497717435120411834563458341253786642558679464123789144943155084186604331771150136464612628960873282301080520908387646671233214073544180068426474608016142211034424526812334347156324075439487944222816381874259130197922625121972207519940029492624111925202664238100517738873943376590474414165243062826679085002859632458132754657537871237018919207787495204638005803171032453546156021924940941751571794288355929349711157144031036776241691696613809173438473986264115775064194082099396870118982944)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5122807850630279740665035954141941659711666026833386669104553192923659,11107034374605667410430113322301990414966333971,5427439863650855990908497601092,332930308274306914778303004317639706818210661169281324841536875018443068842653,332930308611321057657720987688069743443572665406493682292252171316423536255727,249128033890297991573259613758971373403718482991336788862022347753274853940315004877962706298625633992747655486751150071517127493,1383073044361019189504871745525126678717301,40640906812905200992315939333664725293545064712863490991904997784685159295,11330134395358801427026394975010215461702247319,11330134395355556112735580156072208249103229848,2003751406560237356752109458856678964634546,69453588600573950618215348877997577850153876934746603010507415951494624272076974267108322039436518333,11329873010642631979987688069115341109992137663,417989295074022173672672475948474057014638115073699631250312111040,66292422911420253466660680319911802408224197491255775827436535,2460648866645615879945107977546600540791977246112538063946978660378174016435889144,6752628889272586431985721257457552572453167426913998383801894789297514125661134229613673569406793765259158523,2608679992342940621486803306418186639251171330503095598059636621202799286120719359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14988148020048066964403669844894216192536250880920096419613882874986255924676528200359359719968720180944875871009657545512698214257932934575677575880912440420456493232988516102915189539102036049469388517837753706196858596254335005723889117047169315993627908960532746798723706768910275968674499630452408905795513017908526961680324200563417775622680932537868387072169262222334491940844697613871595030282103794450784562357117540641899957446424608821281975155340600919447598466732699531416795414579227716764453300011563056476949913463463763211125167693699336512642155689138305311135846309281979588056066331289521928039155256786450495080186962786735143986949614538234570909836188168014694502926793984575184324142647036600632426344599643038435056916364824433712731843012037859863743317827954052314563548103851089862660051610173307812984720929265640120091753343925680869195712122686465357934678562868453818385254516606474696940754265262461931681352184606605132886730461258484589281917476944822891692011242316573943807685491422298787226005160110028498628490288960471550499261284162990136210414771470429453142372099727451380681119632924768770667508260608264030008859119857110538761134742859346380302056439952262541422067532319640432833452765317544245120353874288986065247196948457836424224597681278015179372885860718957330902846693060073637717786145622533696986956866211424667004488969641721139832768777651201611583376882111606827715394567845644528297300929064843530398267763701211051781212397347213297283564132967597427399186221208120322848391951361846687666988928920721679191042135239841712025902870140703443794487969289515475780601613514749892736168110262880076973564289937180356339098598794543430778469141439741971407061652530498218390711630671991769820411405944863437424262455506134470478997692490681620429287184099148440788695394693629565617707204733217482045291042160678202234164797783390780914488188972136560504470895065590001453904109328857877058506663614500722408648178807118739069431693330478288708168107281018659803606691525517755490201927238070061601915666870587462540625498252514093012013555771633209219705417791114904314935165399425621069973569341792683058215060230044536543739297122509083245842114228647071926520913447813321047736031909965056148209388346154591234134275491621170358922861275866810103497909076087236084029782685267994861360031484688629087009517194185831313142458938509857723497446372921543397623010297802120643189222560740435653733097576579822901362111451777331754608186650344546658196563144083969282610791012787047430443373211432207021256330545505633635613675917448252960939843542876731983450560768599002534004225862544769552393774414568838690220847632390424474551471351813751931413138874242929871740856674014007154749027150990279237189881859032333796424039080915900883055942194712853655367373199003296069098732777368346459512145377)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1101573981774639728495173552717152667260679832805614720,8478221264718499831325115829833688702411361930511059937806081048766433626961635775068443347362961,824295518710032523435756974602588841564899099103420184058195164161763434773022607677559722988599074989269,20609146802171366880559020827518168,610545025103565217545004249,8478221264718500142592347305934954982882124505863207646915431141086338315286961448933999501223130,3208860277881356726794864141533,204721720061820352868305592093864764638,2373978623799321035714695016862630993634527,2373978623799321034505769197248001818928353,2373978623393385635504228737099239473456354,2373978623312543211271684024761042836301027,29856826160113374148393130110919908,3288105365504759704776342021349,289792312475454695394662446327171523814,20608176137490859531675758687200487,307100366086776668247303400,204721720061820352868215531095091455209,204721720061820344604002128479174403306,289792312425955232286144716545143219435,204721720061820348293423014013020808428,19447632882839669959946362467423532065522066669,2373978623799321047805576886790792398120174,1677080330746432330700111159733703304979696,4991675296792387599244421014769,760324676095552307932302481477804945856492347614012659,16949949423931204310805784071263112314945447156,165507709680848610706403657425284244725,93547434852791090177027147439869514067958256248055,996813543697125871265809618908138895984395887809799417,112496354547374848503779767922515089241850959529855143189587194,417993111993295871671351723244404500179045215142741665412682982653,121315965363106834230170358921947224100964879574270,58310428906826341008495062411043148368816629415017914254833550043319182591,417983469899142690917182318795429643008661554329038098772164453632,530755921008999692014396677,552516585762063017159107846,168832158893898445368394525906140701959,6277862087835009888213553740880703999905467177884796462344,417987085534133487847637211233862638628537725810977333662854522121,58860425058551217853592630117376326954706889361457262167926129127101408522,307095643396118188314273036,170161792854836449777651331883433665805,3424120585011674605004918822370614522480607581331425920381617168295187,168829481279119539128446026501866661140,168822178442925920543257926281028478230,28558900489821162933902127735481624,28050395807732266535375045026981172657667324715760691154665696760403436832,1383056422925794284960647464166015896659234,1382991290672593887099468570742695750804771,307099184486332042118964516,307089739465131528630314277,307089739465127130583803174,307103908005771600743114023,307100366230909448509203752,307100366086776668247303465,303084592264996000708870578924295562538,303084592264996000708834550127276598571,307100366339009033705825580,307100366086734873920546094,307098003408192809157797168,307100366086776668247500081,307098890167064992061596979,307088558981597202276099380,307092986488422860906243381,303084592106530002798009432010026919223,307100070830903845093582136,307097119279671312225084729,307101841718174379627914554,307103908150027526307325244,307103908005903542138447165,307098890167084796155798846,307103908294173500708758848,307103908294169102662247745,307101251638697344618472770,307101251350306426884203844,36672854840489112159487731209381189,307103908005771600743114054,2482868979834837340332859417968584796939592,3054543353178562730402330879462850680857929,303084592264994792519623562994049623371,11329398406727215743325200008211746528925535136898408195404,334986226641028157946838517386301416781,499413902772199656649984830293257244415248219201403142587116254139728891684174,303084592264995998936866233137473267024,92815613549351459591379160254450576494909769360721,39593640672917149837963669644027218,2744205839009628979931029968900758398313811,2744207168643302669891499069277429299422548,168831023108737699674547224665827714389,2613538739745424584006819273680514546148694,2744205839009609158380782287827029618599255,307072276311779114469903998816513959257,2744205839009628965422886755569110377309530,1383024525267335172404412955371638993855835,18198791132449447149832484493658079580102862172,307098594983131015152936285,307096232646968075723482462,307100956166372449975543135,359576781600532855831106789888173024609,2482868981214209553226514737650473059493218,307098003750571933954221411,303084592264995999232014138316289221988,2482868979834837267786683655390928295961958,2744207168643302652970964867414453490296167,7400923361682936210577533173883095023130338680151303412361676660155752,319035490691580148676016214251745322346,2744207168643302652971260015324030889633131,168830779789156774627119493291257898348,2744207168643302666264869220414928470680941,20608195960251656454001572108051822,1643335102943920579979306351950993266634736037773190511,303084592264994783665348642753166452080,13757044946469004767318260172465185621600560725304824571250,2482868979834847171306850364480537812542836,13462201177202914848537161591270583337356518826190240490869,372204448214187183493388151736771028342,168830374032016304810516399943858791799,903433027549132668327143368367050607877490655966065864077508093304,760349891013496713358724892109760946943967327053686137,51025849566636693548955636560262644946883374180352741982250363,51026021257036990103728395195115776565553677782873036420294013,11329992833241945589760149939976652328700192126,2482868979834817527246125239666007328695679,51025923171335697534314733810636187450452803671403049943180672,20874880575547496070290700538415358560155477377,110282352028676482365039360300795876361356567712636662498731395,168831104367136380606749365939051177348,18198791155047296643706699561977253472787768709,2744205839009628965421115706001850605249926,2744207168643302649344630130307388179490183,370210605863925048749405411305924601224,2744205839009609158382258009213183010809225,2515536087546064879812092277883620716586378,2482868981214209553226515854543180647376267,168829237791144909664249031517167429005,1383045794537989254786448080601173650253198,303084592264995991410576636665466725776,760339293297698140764665043393040816272789198972134801,168829724965156104426879510251126039955,319035328382785717596089706510765467028,2613538739745424575536073674415366086272405,2613538739745424582797893724240081035142550,2613537410111780607009648099431765003150743,2613538739745424575543157350240460120270232,94212971553158947006783655606736485354849835896542066540553626,2744205839009490293164173691560367239734683,2482868979834847171306555216575358459717021,2482868981214209553218398332387627442120094,6228813244119153518729553289971199082118493859386843702687,2482868981214209553215741658861888470263201,229801653742923185719650872887159655735615815414487341091881459859113469486498,229802426967673572933918800801149051808452918745196414931089119817333219927459,168831023039413057474565929271476757924,18198791131117866394533545026967080240163857829,303084592265006881778162103817177671078,22525135701626568128198005503684827968646686119,27686055507051353497643337306434215343193212469590246102645668544978086904710992504233,2613537408164580138869001782024896369862058,168831347785736806191627060908921333163,11329611663150120178156574387632285162525992364,15421727935245928610239054770210513740554830303507455320887787928691395793928997741997,168832159161389007554642827217220150702,3557364593600909160978377923702099744380396863583161309162895014100926922121029040,3424311485839581046473134710128294220861213878466275925341698894603697,1383057091596769389026163477521774577919410,18198791133111708388185531394110883617915545011,23071653675286680024558564563630016915651922418345046862192245820072057102539092501952,1287149616531119766429520613363139366801217404167169476,6228714463779597514404409728798689162559527639950496310725,1595444614258540900510309022402257422731540168066573777,3486156429272598746064543065556,11182081286550508027779802971741086310479593716610870322646,1496454774608204464511978438566686694120649229806684705997785888040407,16876708003264511321536723452798424,170161792854836449482503426709183735257,19311102254584505124714181668840924,1382991289699038226124188390393227689076189,13738642115342794033728601370147976813503882721,134834855508415023872973758531286320481277430572514,760344775445359588536525363956420626223541434890266083,51021133306962490640352090236470333646795921723075309776712465169500087782,1305108550479509922711904169147835544277258460426839527,22897948662031411636886888463086065749326807539508244355739531029286923265747727722515792009894515252661743756932467979901470985511085546,6228723436303167555555886223611295981563724025814963332588,11230887676644313469867269556593129801776845916466735097326,12971802565389479690715192000058406449456331690880060728815,110287305135085602131294417955153005494398818284159143631922673,2613538739745424582796712267928235168703987,337644520323735848286944739675936794100,3424271989511110128184477381956905167505272234824420579240638800602614,2744207168643302669896369009772262787524088,993820388254587522227165299459296724293934599748462073,22525135723558667591389897931961443583796192762,4961048170225616864913667043220687362689411227458934572160027937842683,47487439067143858110996025821541719728917180542750836036884848387440551423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 326760812104345725154641948325245355566316093926853465787726099559136883283334071571936543419940859123464365519928267000040298658691277490318468050164256011353905723895724320672701594980393571826897783726772698880247436792713639464472294934915456373175033556796594071102192518211145399647888022683495886540414937836292291984646434597928723232658768112060289628162433467980363072288677201274550597968273415577988026205443000135412196420241393896742967082155849289732182188058192591570359498386730828149755355387397080791453368886810546932745219158124965493556092337915884670743018826951139597913812445034444183113411966529203980753560333924730813136057764892535015084000177915650000385242409606406708420135823245899684297901501961499798011210599932310410900794553929623048148437233118855340765400411953056521326758967342096005200377000825919877578115182532819393152967292425287437981768035075115588054428981121356277873538568339177379986748586352056374715419190790845592263498377283825392855429470660152194173071419677122287401036376096659755218070100954265804063898064427013851749296349051622356585076896978730635133790591394931540404805883780564749959595091248648970172803814898415040924521127225364714265298445095387467166050384303509936067161267044254168870832009146638321549093421292150453478436734393354615806665282420400978770123498918843927177180174177404432062323006380718739997487102252231351888264778042822724621723206081119568194612735603130708258725908247814833017320450072785534545028442334822874968596184218938729013461328454698515667853940240996274544674431241013957823060159943156631009742760812812373764025820417073483338199938546099218015497659180769649170514062268742213948302713700763580761695859204548248219101265287181031901631474108916143447254381195532739745578875233404785827953861311467773876777634251339312902766577350757203868574545846564848680702491304268631594183653850123306917058664788059731453075280838757483365130874404317220770095389628686889623790294989994404900904500088986982673426487613850361618535990542192852400129877787938861154649064207035962133004980581744700511336731619217482428811041383669238651020738470298793989535961777025566510937415196497054195442542339130690742782027925090648226987167527168770401043677620922712461289969215721550941753480567100882101974628918205427782479815339091718285143199938077133459575555627366184759401863598014061814961958836525053970826502688433962699318859118971972318999428007387647950837546875886017775810382446750545444624471928326434586668968148207138630402238002506335339318896126760184695308254091105704768672400994422087354383572139203030474084104894648923496834118774702102612175849566391332598214546331063732057246060257600984999524488427636960994162914949773993976974063304144922864819667370870154961023982188894669845693734879405737426309586200135392763352427712969498251304673042020381909683648694217084196156910474899863403896296173398558830757598631976849760966766852838383044639944676355634386969620865731266891301780655859281733983153930655547064475525826414659682418248496995378964993436313027278719305671421098804789643744756957121625938461475654430835989303332216425002113594171797214904621400346563019464267863373076146104655454139157438719855007246647215019867200499559513934179221212834746371645841914416977094666649155627977104210400789031832910699207383840809931129669203575232148466560514108138281383331444942816889146913663041523803791065979481045215130854277695008786588474738652045798548731399771229035366183193813227660602033314662736561755055467695579505679811810520736581652126708784016693116679559939265223325508535652991545)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [307093723763539117212083718,875475115072167010579584990800247427316892825760860527772941002249,4152249781057953968790003072927273358129478877984186852284827881809429,158193547872934924353844228935468394007,1382991290672593887099468570742695750313496,921992697589342364099179156150469128963705355066549794,51024574356722487744462936791818683869790189358022665596675620,3424326298393654807161560656718541050563412525776408548316139083966000,20874880559596192045024824454134800821111760438,739185218440428585362804471604711818866787505355895865740719858147839686121746225528421803466645024384578,170161792617170092727104873071808620100,95156488305379933539184449680221342825022133568962377130704198253926100915808155459182538596678739525,170161792854883598031829892273407665735,4961048189910632433004916857863916932277807794021484723476973385524818,20609394367216569377746364729271891,37971137012124310844703049993823843,3349168101799296931635292216685075941640726355098394656389981841930054685925452690496193854651603367217622612159399831151,824295518709942871969968622910725313644118747949440551479434981155048223477766135354964812990595108808316,51428246223539284008898753593757047010029642902754774094358147,229799996164354384529159866755040157486221349906530394478625917670702379542150,58861516995634624017650762509842107370035565296441778976277115378335852167,96247509675731361993057259905006322101209763666868301396618658810905919657992184408057817203921233553,22525135712263962145182320453361939217178175123,760346233646170813457072703054632111470626935273432727,19310735824332876508031026382448280,168832159042517742478998932345541895834,69453288182584722109336729451691829757615119719540446983690143013928912511013826859399013908930635443,1034910270473480775977801396270801862650763003198560274798630333322037988307900731757246391995,6794577987854740846380247558351738524522274957897315589792746804356802,168826803902016653964723300300637021893,22342574690793843730106541743169131558375050303925221109080849895277159113678777329353,3424199573449079780731713316818161665466738402451553350374939298997962,1882430197959508890893426907125277712171182639279607400111335418088653913201944271,11329562655176176499870603362590637570081957584,3424209442859807692519860482203708774724270402861128283964075277395666,19447632882842266108375631062640158323001403091,20608176152002101870102365004670676,24845409574301863251820295605631449265074349781,2379423136152844458223975505829400452277975,20609394355127607176186391064225496,2816396549173587948838892848225541269772920174261922436968800233348833422233151198,20609394367218045963953400222000863,1600855086957507625270487396411640268302049,291121297052634362819298852680461297378,291121296498029971516866750780102518499,211367616681540250388610334545190790885,6228813226941959361773954071451731696576205106125253748454,6228813226941959361773954071451731697904514814411626620647,751348862987041397653464590033461295030968032300443368,91717390485000317086149685378193062459436011988713,6228813226941959361773954071620091543247326531797907515114,28052080927816224917669413199401660049180795763817855763078022715865671403,91717390485000317086149681751415603615548487870188,1548273677355422907521840880737896338460202176209456891285941136322657178550585104531607332589,166838073610378515995154621901890758382,28052080927816224917696351597581035819871934479273838396444776267562198767,467945122714368467495922490789152895329940663670215348466834891404053859098155243808067981564402241988588143317722865,1508709613048462813375681647062626110558851941948368629,707617985767314652428713648920495690702736303476486601351018850043,28052080927816224917654430613091831837833133796299749135486205540564051708,51026437784498310580717238552520816167949590297329421829383936,760332349782149380792095887140883562711898637038233345,3424120585413776923993557555572166946767710100588421166274928177161995,9024094069294449150327860880934621200477722551504014452519,126335341702677306999640402642394433951547174610362350013618175962330005306256816521455455,8478221264718500142592347305934954982882124505863573468415909033738048509267113038336164565722977,11329981941540770385003500148563980551740991331,1034939119228332498941054178446495202931068464443003224516481334561371408175323973663485699995,312791155741088575486666538308289751812997516127007932412583601467038821628477032446898865219973820488969072131811327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 163769833049544196119572741218707669879011237094996867644071704024363969680589506725683080800319564116991031507782003439048911558202196521626387362809197691892709748215761681292881849203307966832461453440625694786515121658575942288334970889809488636636473060893738671849533631294986153114843077473370340883208844585381692699844134332898151868922155205787342230627465603733896743673856292760560914874563647608185991399581227333168208170923719837549383058052271292411322414725645945356592692303542887434430087575045702594363265264833538177990932748154947600031831572072768323211039498022412266816298530893825397217399830473278435473424281460250998002359457096039270718833119532188236169339460874788151022351649990301937639998200418441758338559554759633418439250552404447348337674239326360838171653793583150760206042181507521994664465511226748309514948981389904383582403488997831329937756054565360738792744340924549831486138618901486753345912775679757385625520042259518891529941127012906283378570637428519539022588644707081320508780287061469259179796219725541906832079930113419415038190346549732512492334561575665303203166590302869968550991439723216617349073091384427328240360297635881264122533781082066117733832057940512840181901319042572978193965850721838486735062195401349991627241046382475471144019371303516111242562520442765805569945337311558883848440284920778558107597918486712676642427512002001184726707469239090701183098625124811401997425399037094063714726131901791379804379268593629963141678194442316028058571838619086059264391283057996619270135712171779357966777899305335788436115420525204280621479263576875569305190574348068361247914354069124537297243573900061822260577310971890083398731576295288583268085072762256517500710881233640478026319555182866019504931943786736598172833321782148590289550398287246108885576296501887193131859898284018895637701827597106551584782902791758389687154531259223800094985783377094324772609867461456544680446985719255044476529430592259748207638740348594932675676995683579382791459116029794514127073279166864450375671199399827818703452897213489631354048148041391496941111876743108480330211959707940522842811588132866880567331291561201424802225282995210827150344473777127194162238573908923244445521783702238484557914793189261393681137302545094489066408831976941565381409705944495361858277909534878927425676413873641189771016914329727473901474764800074657282327593496142265161147068191376054660996965778449153605312563242880024926003454047034929802675832328797528459717364742481897721882387454227833147503970015614049260717226706151672039399348151506910421577118549489480545204304153490772286434050825073699111780597891832710035167956370357081824868997065125295967535201066307918558951246838818724041171723050656320015585756586074883813779593090350375584762848427561707062646401131035245364744788623524420549051717343746698439195531832602682202429406429425068479648566226090469254736197073936135106761744441994937063921386242408852684462815442912741665396501698051123159149819596016927516652894710121382485902317265786892828020506466287138385481341904368786214752)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40972983151059983226194359520012309,833271997587015470121593245788504832569723285046332827411695918459327458240983726238750851923059648112711,15421794641440100952104541338182914300725884205743718268965344872279450522799728339247,23071920548931160891614839305914652759249134340899483984345559110593182503992610105648,2218644863188191212286831405363,111831671525796203133375508716211533268670871165278728814269167227805636880037796286233658577788184886,27436385089943147854092471873555881128717090466346619489561336469812592244088688743027177437364327841871979436189009282443588,976598161178123209755484516698630676704790975732351960107305491880364935662481468461567974974230722881863,231298247588682215496596442949872363848,168822179037201218519770538312713283913,119487049062536744868901589132593915650889394606182753563206016125196264337912609020881337169335134539,4660951431707867614726223622386004804213956858542512696462453158397384191948126948818725205325673869493774686,568963250168793641263851844711502119498687381008957136905607791921355007492609746417274360268059565992308,312791155741088581775846835717413332581760883391105973042822109322629472664950402972773543844775811466810643846375816,2562385147830997655188502918127776021881427237425096528793531036443174892351460138792077608959857252159211096482460576166,229798339745231157606262197047202180490182365682895752459703089146451581839806,38182514128552219666413713840521089700779842523629077455912618773219669492363386894691266725876846436769194944985,2562385147831089426491209883517845641692231216144529588861719618193976770909955831938198023227543469600644614521373174237,38182514128550852534492616060676167911008601413914004792935295641739340339825851881816987375449507798776090307049,4242378717164615592477234576032248113652319866927024548330,1040350088792875610993242206452976321457778525336044230441815224708608379862401389446170530481899316419052254875488335705236082802685580246271632181008189745685247353737475844252178001674450872831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 198017316473356095669562928556230476761574972459146867515557762152918412391019984880430676461355151610137773776250994055153350709597549783513547859613494893847335705189712263128697985814348690825833496360677077068200584719181673230212908343600179419437307715136506529827688571010041213353272068830500689850113885791559172845156019008273484573427104845798697758967840265098548884959064403859984779394190860089078654627286445290744223415713754646743240256398292788659918793742269351003877901598208763913117642756720386186221940914763469534331508798451589722297295339314012703153229289023771124152782203093557188947706008444542910663932203843957121747235080011139310938507721432639289125275081405869966848404521402935705454201910515466999472758005610036041428586168969932608130426088253607442041921552234778006913117354150479203069346525370713929067301093439441094803318551275593449472433028297149047215448827767287249148674436867629006675283273236874048636108005797354135101589279208424238175763947472383446424642136073707106701872718398543815038535799950794809871683650817577282502246620411638045505547836696956450061684595792876695157731287742249032879738231366281200685579918863032734368571860380944692380096996330863675725384362951189086704187736590140938630835959813293316731353332801002885598389700876417767153177823322474136957271193102488557991630181288178893565893132306357229807218880210201385918176821654072065645571235207091787482554396020041708220580955817511143445509723329472794676324838254308252255416967961400998069743879269040183755972438397725314911032003395710447500838053904754650038460422430860197530118655653840638329166682096743986662719858950803488784744307838626930812623349833483864762549501174974003834368609905247726703221698027875972961919993146213576177090049173759972919303743391591858653803120758498807508661598119172093579727311264544965483832859053389664850617975496096742217126555753433581525823913616672427643589127568941957132158929827081502606373664045037784300780035356587001133649729028116059169416934839774796339828059981022796120377182360077946456052194390719470086776766214121137605911775528215544761389079410792903172552258741197493366934366226418687866715595689256340678546143528442761259450276428729887834430581354171281066220091224584082373408935937479954544959619256799692685159973569738906564461061989240436292527449702576444788565422096489359739916676957135166775598863107301241980606822065251590492255531778793523795454610268911375629969630754587847501504470185771864809994459813437433502125880603409427619896963744249918292944872270926177889116173888706304985891614942326832159291627308037114249894562490503452697699666659522165005277875798745346833752511612991236032107070371736284473216808736763393690213595536749343666961351251294425276232270368928751033074023635417662863494223639132599738198404955018576165633412)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2562385147831089426491756896447826012258644573472151705078494516337142336660324188998498231561346494693770615820841495101,4660951431707867696207662675765448255062279744561081718403244420124726378263963053938910759226508868807928413,168829156215831155805295494992833063531,168829156196022904480022362690132159085,517868495747633739316068356915784112336909208920369835,44045416305798143902831018554560175444627821741914586131484894438599995310652859729836579264060985682339667296568072122510086,2562385147831089426485741222709133111332436728757478039852969791166704897100880070536077020575998902098180166039046826769,37682752606192001413181236182100819036614946157297012316214524176210614486654065761960280638364561550059537672060047020108579,4660951431708034627244285022410804704641930561413076610305072852070376038580077865757651663978819985220938533,20991059131032284581748792188287592828641242750094628892726995808110342646364347519163337101261353876283837096705816885570353,15421268413425887315070037068894327106459873771377006277537567284193897628334280518521,69453588600573953107333990263471128424554538219726183986027370730723052233838278587888795108998491116,1034939115220962771387855484184357025823003192518866706843457777085758322886964295882128862191,69453588600576439905863577701761759793620441685143707396335113593498430409786162382307443602802977777,689573290951031938981529219540638780896296721435642842363216285349388165944022829164831670631663645431225350751366133,69452553835171419657358111320364733544115765959187365822273610363362423187391584327808454198709824511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 417511211491133446588827966186519640279628495703064158709556938863386991222509050643743210759888046086349939257298599643769107218406561039214051827067030718164361548646029493046435154132088649393676680884978747132730202628340449280927413873517490809207892342834152403688010693056987685023491554998217248173032198560638207588318633813681746323728582010726099897529334934786242156213708122385598939455158309898781538548916264290336131762188976569608032707235293602633454243485292345469897421870962732619884610882434907369733552164470346046270647709054719613938092650572214596116249289336936228880019563201725304903102686939524874379677405214011417529668716866514468417790418342465109145970813731846360726851919758377097964297290061870517033918511413558480009840962886404217575869691014465811981172016149927403331506547418689023711110363109717355331151514199897061415831609764447872063618748867909449217686195798798350608496581397859690336883571163552111137990829203939552282601803612325621596452292596854767177418330393812065879267269777214645198091802850049776810749749904829019864115053066710683398626129373956209854410763583362983356121558318792239230863549621438044674956698749665450265955057992771827395990527742745489184720975229808134086947689061921634109603321405112502919375574223421779673049741705578431890271866491846433755878104749400899831869906390508719155310435183368335561730464404022030952730295192973520612578013416860334823292449427344200098830029623091930797906280428063174671501328267351626828019121549357324750814500021411079669338631219177339262206442213229043666890717633948032535532464024732284734432248042118752498641519545275941146012975011508690857349855586054829710786449432477462970008297139129300185132394111184253468426135135939047424232055541378785452302002336153566311492228534683839697152486501989962049838145638360212381885491854338887054867784380413647152866660931372105134556224773954340225948840321349916598179897576830382478190914675171965624017048561520890240594076605963217811592083123536703180541644121310101131068867080528442157367771668691520549657106062915626947126867301279105048416455473319844841747019608972432670688081565649657010095664167809057864841996815863422432137163352670787382249225754236036065128875980647557709453787933877630895481282776052060744460090076019515257630879598301805366526213795232729369456025213495647641772361199094953364000152869375025315567594957107073842810179752514912522261441933536957441747606426051155978243080949472121821367318593580021821282972980348000732086624509108513944180630020876663431040773784842762898245101371508090787606675096139035428872509526968291831900517805525150549269302415924446325537574838193124714715473673774623964788511814951783153874063946670942297209040294200654958496928211489963177538548347177724)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38182514128555500542374579694186723347153625658684392321910961843504967667667052059028368698611792719579726326904,4660951431707867573980529770566103804961605260576836613858372290397345780650865105520028132492857092021005510,1034939119228332536031812284342514402040161761935356170246451158012680144360421696177405275381,41650641809783094829819813077010528877557820679170684327927457914554457243368493243064148094699723087635028381715518462209294,2281606628714895467685613366473586664968380485344688934359990197482098906849479244052286549264,568963797815901815898108317567480696251496978354771930951125401911480273456303156714570143502548523396471,28052053984336053999971092287493281095744242425355533912980793441617292738,69453588600573953107333990262808533779113872274573702566882408126830791363964490654293732368110955973,69453588600573951164665098037079462859651965500103632698243773609023204422681725697609961592181599709,38182514128550852167373918333722372005564380542706462063421696327022306381803157364750267400938840959708752358883,38182514128552219666405565697222850606643283618706450500423825036134226436826330290248763178086476390840095845867,28571549141142220243998172171088850442056516935934998270528797529146768178233133599228135097149648423306552170839999564086479904694727807704939657087249917637930495]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 397152335574836542849840038980776745334596071570688144588936281116792153844804290885390073319642168192875462561374801683201686714747112090493311209682635931572154325971885564250296880562037316737927670833654828973101896833091917147277022869119368061223367224876599170778431962535670013181843478979720081157520832293141535141696066653751636984675741206121554473275797357826876746535864004265213662237082899778978556322206385813554139196102241364473383536695868621736365681891393586632287063029755759985680645275755388247112388348220100948526458570148167537261779459093878598866395107478182758336267481148727751371847467680010483117958955133823382021276000348950404829839234778073197207202055209101703283526806440538080138164359271178947033102219555615066035913836705440867629874559702365457860647756749380743017446878571901426431423261502446488985367860720957440461389402077026412370586935784283089864153874723362439457264435979736499403998821704639523157339531423034167871306841422752865245643826141590409052031045497583441070682463713666161667118068263732939502801003069454853775863334255088553915725475088342704163095397247176052245722000435291476999324654577255845728397325299208653779262562024813215215954781676801162327769602138945934166934787174056503991826286810929043223167169934441392809633434051859494329753145187822066280454696569787140238518365686486459987271052306634950609631362855466836463779619434101627811526165090423875387719755197593269608339608245450595885569103747130770099319610273377135561730976107767154398994766212176515307746188263793130435286130203676193679738893533337984850957828659924521666969424213444366379392683738058885793580548642370004977973130760193298624040963273889119277385593615420954859823081729281591716652539114133476241902635372600105493973659906672474337163060954141280022480196392851918808277163983766543588001774603279461273173881218035309350990237628756513596830099306775087206689658535804773559588930322220944914250668752328402636536294074993580698608252403462273245070515500894115858363021154455596696605072589908034686951338994065225994457410018077532491235458472937797973983151487529828457968845862968958433914011352855284077489609516788458609073535244589986308336533547676109701775290765514446508534133831968808868130811170198009770115094319853847274394106637207690131100317420115107250913543418898213178950596603521052532740278078440405143676610973221120509067088073114444820073913089191773154156443654646944965888068939403324764676605698013642703365927251217361742293636166030790784363079037231202173667350878919924718488920414506333251621203354314848462466422795433457562824443691162057194874399445909294502172034245808633647934450480254550031728324259290652806660673748295559885961353524415690351851761711156280180324471844712730478074227604269017688630131793)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771703161649568792572868503219855,15421794581723650908119823586576443239666581171909311008312840780713412584068366839567,134469480099096259662322589890241266940821434314597,126335341702677311527320835489824337453890388632412842276840457200391791541451502735437671,341204372934844743830082215543845129486538456388009344315196919782073262225383672035259608656560915810656671907294813251510054772,208512755167798022159943804474690649738749250262394906262062670493469861050794619581434003503651610025210941097989340765727338367,41982138325042031152890667959675981232941874613783219625528539914927662017173953297032250696979554669925583216872599356288910,8478221264718500135172606233252994846083236367629704509356764238430394366404191792257188342378474,760340388977796886802296448065423512437130942644760559,1408686132440353317493355071920634877342833915704387729523053399928821489484461830598099381475136560798674490148924717026612500082687]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14689082442033301530135573285945650005941669689757866009668109055331171322461695323130006351105806321242346786199622691300797460522398674237926311185706905903524817744370735479083132051102200288427852003664268092801851077063394026219565194544132371600233389589764919434422835245946752554859457503235040618327057794151052641857983564487918450231916124527602475874099701161904246099692607441317434709901652073706890217715860546997998523269857181703539912425722722305841570025834178149854790064452775059173044106564641826798426430451496577171394013535150012969808911385278599803287531705718305478650773181721705195470710537069304470269922190991666955651022119397875787537804492031478270071596017499341566073497680104189615707768004526773723732751788668940491295514628006933663873234889499791253706945489937818599137201728364174088316948572728491800174283236512844371241158865023227500538498429016716522784360589398832812571989273287886649960776862894903719001499112710671453855151740282004427232153500756355845830501136077893015342000408971606317999796042897890502995094578877320071143712279437708962259564853211833230233894994839245414758613623109033443192386501691713843382452591655369159636571134940321681902650638594651423298718119916199120996404242941299408316783868893124889993371026071769526332987177081316712791991821087732075973403952912476900465248700307453071568386698827331109225914972437698356650397503749267226643196317810008428155143673197463954611973318676555359547226752482073178613589563386836876406064464106004505686667991850287779720284168061624405618805344828568680388078068115967092393111357459387375718023085958163833281863623577507047497872239056124823621256153370863674746437240026309305615237886718569803442835518613796240154601773979108528744627809753484693374206344102241339008835579188102245952562064049790178417206544789511787662029457679773736538585890353746748915468671335347097206973455663260351658294900514739546816265840398725526848373621560299333628472740453856370167489374461162154257289289567456112144578371055838588137981012811229752081174011690816218093308124140008723905445305534142140171257602805892729416555106268354804731900118194830814933124884066613277099851932257314666175482603165917553515771033805424664953672195836237593569738113737871618169968022622951726250633632778263830667758667984297375177502909579443297634764161489326519265321999604233907008305105551909072774330471887864936697249251678935104405898485323751290770397380042701990178248214640711069939902834646849537168624926195215930071064321375301596636674773822480554854721769662871986411566337297364825701071143070990907562815296171760970554436671631923081345540313071826452425986271694665210280430851969750169521862135696792887663194505776346773756754564528)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [568963797815922195709016553743289737454007867635870736003261312246162645813382253691465277147971315675238,126335341702677306999640402642394777263475229841572125255618605166827967818977705921196345,126335341702677311638207112590476151846707523845916042173473586313449911693816566533697850,1034939119228332536939309242808791443763478292597329215464959885638245872491769126483379990843,1021393056021679296454099565771611668797264594301594397548055256025471713524766959126398642371655180071228,1021393056021679293966815531996379917174667403901208804769603611012540087002044806876887773158808423084349,126335341702677311638207112590476151846707523845916042173473586313449911693816566533697854,126335341702682740055092560812366508529339703945626205792679435265359073426074780997628223,126335341702682739834236677715068467331427516352761391314243948155906703660874005836050752,15421794641440101410440093340976708161767301276536375927739818448034765374842961244481,1256566253950348736074011201302699200578622234410667517761863195873781076574067372037052131110335109247298,408844518327540551741076131289174787486394001359775101984732150805039149289784431230991646920227467581711382919360835,137805340644412554104270562321436884420988602852652748852296557443171301524952343373024886878942376260,8807608129509460723037408111500467089672185103838651982551332518971866304492270674737981642495542719571669317,1128900803646213905523685728523329383141890639593703404434707713230747134998081964697879148207780841763142,1075147476746760342167652357356370088654708071990031698953752749396871811033373394426581498473739584647495,8478221264718803699448954150508733624597035348339320063800339299339766928948721641498598757740873,137805340644412554104248330240413774612962593394769831534800249032985389917355916242350449049242546506,8478221264718500075909674615968452347164743013249507237228003181457497007475849304638262738006347,6092258070819684143976511527436595968699365874525533646090684161198483360226851311074525160678198258033602893,913885308397144691860604500284812083930722573075745434341523072556586124413826668667762334438176296382798,1128901350559027643221152403718069018032962250830691460763427148868928803829751400097028361508952056377679,137805273882594470767704987268524779590256942382200751010752934014389938181973717899100466012057874768,1034939119228332536939309242808791443763478292597329215464959885638245872491769126483379990866,1021393056021679296454099632472376762279156336905231557569434369987395023253586305173173782337442828890451,138078680223192346226090090144227261974140585115164270247239732733078209215216192655415952051464679764,169715026434899602366444502675982404266491176644922654693766477399871133638325456846582362915427357771264779710914466655810992288550650753365,1034939119228332536937542395744013059433853089094629839711355123430929378331023219002171306326,1034939119228332498941054178446496408257210285075419390143632052665491265242064072021152739671,324943386133169427143064606250778304622387113009325405448550792435068470756442107533734018302168105266484323602756229597086462297,913885308397144691860058124658873597696929632693799128858364554399915350662169349432053090379445991223642,68545958836959416368583635786014487891325173513690641404405503843470531100611042948360638077254294276687341400411,1021393056021679296454099565748993486147973490515085103295096272882892434581095861387739467366235675668829,1034939119228332536939309242808791443763436386595372758227184311050211704029460436772571951455,573444107586118451855873451495057622241311786380361392909562916625552581753167871686952710309515305791841,14992457374729332470908383667310205126767071281681729224046755689973073467080864599110738619939150591360224417987008053057580625624674658,453161253772665061792375009651532036184443705375282239250837055371346721482987776999963121197021456996791848381034851,4660951431707867573980529770566092044275361929883326994018976968094697010282244335102089238747267021039317348,22342574803879786128428807024172165534715454423583843034291555519109807898027519750503,1382991290672752343424497099417882838708721,15421794641440101504799906676003947443101854081105083285469823926926769058705597116914,4337826003352876936749469109241617635848092164353614531315181796643691771419829094486911944959579793889134064362990973429,11329562655177474544339614326274638182269628918,134469480099096259662322589890241266945220555354615,883686971806771585108056469476274683688168400839911674897854738936,8478221264718499831325115829833688702411361930511059937740744175618193331939512489039596930314747,1622040943722331374007705464952079135704425703106631031029264582485450356816486347984322444456222961025230086425322348256658811908303514851455487]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 128912706757821584822397249640774508100469569214548282364201545510522796054749026535602520108712849167264096276580632630113871108492312984293664978258941361441250036427382385245799209492941606198877843204876908644694809887024495155921124405456121382456696429695965017512270552878008922030805258364903513602249848458185974438398789480968994453021684369786692214461574632105524707695887873281968347410345792365507177544662433606314040243521606640212124639611724030702779623988757037130078966008983182364879566930090924060714764545753285075213369522181532224786955832842625051732516923547466967925107745267846972278345307994161037540192211181035606749554272404689546975226035910782730738433528483714626396028080327068297122129559101872662979823961293562444520792182297298920344994575879546719671948708356642299165443416797007453402138807463016408961347282010205655828035901099516546715126013132007271636324488967519831831855377955073111884562286408534362605559166470480720090867932628233122528415593005866650527172900808351836123386443860310207893861696012196774734061063748397085240200327347080094126132767807674387891502776785437043145995914264541301287821662269475257182022769714428602524333422542201610975445584529274748252834880538461796634176986606483821604302273347574870572514620115621165483972014051182106716913935881481642069803768269919486565849345985891152323305798185616911762378324312209932349003869497702176277122990137440823450557302658109834945547427765128562727145149778361480709016705501260094603105687068314003975967068645585854835587354759309764473544685966186541146361330602557974973153282221124783429936969795439117552524403562655234738716665526669475239055276835958862674495384434094362253832778302604342976867168121520556373191116371680385063928167560739554354911660822242515999526461855863448068282428376148170398649777760863283240458211378928603957630577345261654145658146546856444869661090911678639653446499981794632477520981705775397027227539580179507093331019092126503911589023648811927178018542884142946849990415412465665648220963478969970033397921433337496765859581494853055527991045611282371870451763142830658854624839388766584955718162601237967382785506074604806782208457982287678829829183025540752931456450030201666870128830303715861050340799319976212723731705069907127473376281275358145904112361979629076006544624040757074868374321104946933008055793536854221446842308454616329696266914684447497502407043647484853928477553402673283773762897394737697993164257534096369124370939968369329649712914767541915801228143634820281310601167922166386350178020942142251403083458357954394960447638942765735099263400192719016138452661945293405447506674228039013577654027542484510647473740700977264502419009832942983476503039564102371832542378533247265371265338877177263488395390568796102901387737106168108466428850520124793219181628414792001816135297809705745062073790168217154098803628791201833559605634715657038062710112147601826081285252909188030744535404101431683366048290608175170040138209689886)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15421794641440100952104542543435553203521081792433942459114632122884206723258847965965,69453588600573950618215348877997577850153474955009313326306254679913452050068634214879279529098064662,766340586893949322100211812217462064716816473251427097,2562385147830997587986590195882975838296138159383341632615128467884410779686525685975752198926518035964668715619122787129,20609027858377826636344622516187967,51428246223546227479715331476524393137116185661497630526288762,4697654129345482377974670210132422772243069508040219923231984105811568664918779245494523336783152394478400384,126335341702677306999640402642394433951546443413452544048427326116907903308078127511614463]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 30270628409699466630521657415003490940560891979328952119877939728722167448407383791348866094748439819159324598360577033075528317126837693854457033735869321194400579660898646587105620301081685043325322292843669156503244562759295146177849042749172907774188641273641206467029663586850580366511962710077293879925169063185321194606763316991709079882808918716654375718459119571602949962651009605634085416738766477168434029466908863196501283014740893497845035324913303270840057404267118790096778191444652228992263303460522325739242525274947715156649703580575599647546214995922703600554989538075414120673417979229957632931826617114712925194116348152866240550150565055979802192463735211622975615083290787867176089206810955945093146276590232292383487497271663913546171181151276829322174743529882112951124293618762175164578022406554692631599868334187232083805599263179037490061804514030701022184897805689980712725052887859207955912048610967767233214173974673490052621272626097961809640171737698491778364286340811835080156394877467429642066585842848392940034178726475596905041554117154406531687707172562875429439225108347504282051960234916031958574733563132773996715504567520710144523399305350987797303896808160059484847204628948687975148022492982677978438356923824071497782273532694125594979667413045589939965893572970856675944284814455954783498186562819519063628102169908215495124896943593610399120731625423191418314331334114040778890643260930782180839091125787366776837220966990896874526690369981456233113042923226286561280657287921346896962048151367336677460988795546463529303895139124888993155137378170284609812602845446599359774090933363329037724682586365432428420407850149810312355213275418011596825717158969293592992686119215586274129299254071995146283894499700400205958696872262591158108945024531439282939204715355353867831722141761834987714878178534228655503070356648898170895021483611759782639324715160830634054851438154811348262923982068998249443728796994325736633616367850454936868637608849316638312155039425804045806634466480691667950896416105819792836832151635742328413250859082960556961824338240295592937137358394080418085808553324792819955800193870433459654795409717195107805911524981103781565964811059446688306702270156476859903301203424842756697077089859884678201564245578215643762915574660642098461886907179890863710378117651725678280759663663828637012053881921596911880594715706869656279892701052275909045683403730025402691708356931245586154743727512209197905495452883940698811299221119905485332713097312075974156059599851932454417714482922183437059240597022014278436897410463267660259976619763077213821102939573254267306031475397183169984843518778054877573179148978748687122345131902136560826816960636673958492863257804779944087253324772486642864358355582989243415727246965088)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15421794641440100952104541338182914300725884205743717619928237555425996956487687189960,15421794641440100952104541338182914300725884205743716240704577466483842043676213753293,1034939119228369592214245317014774845720711772975704238441706051346952041854830959421558994400,15421794641440101073440760001593710728429612688790992507275513166277609361047833130465,1034939119228332498941054178446495202931074454408088398551431930152194638406031549887055771115,38483182627598191473486351597743872496355935523063002785330340493079139368036880911376262014592185375300459279871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19090712941188605613915407309833007311357930211921057511984824180606374866711352087173649672250156988437918878371057801574373615719234569880058541122955655460915578990765827080335456038788185468625730507885711799909056573791330240258786893969684280254596399559190003465161486253278055775335775785616770489305458582843577474576866983205337156394575785841373964292899572711488495030738741585282073200947811948085010017590730598981433559600930567200452259650861441955829395730623310993806439792933873599152863931616116902020159382273193462996155092311512780243552756779532497656660918178537451242148886033935449777620911634005504524768945066943444120198551539832632054949717930572920898463084673770254293204301293538342025318470689023417336251545040609374214633114434938138184073908962224202745946875255934614434327611614230997395334427795225735960383047402404565129870134601867100007167897459377117337350835923616881468719310659658749606024332177407993318549070596405222119017764098348419531568408850752292572289084545981763734226642864461361595888659175329451532887770740852949387244525486860191092872344550079540220217228154618624766316099421862576026578232755014358480250034666565582679349203258022510201347776876395813158653362612777168269573423923857950814190695236907585318704486147605508790682855417109297750617165745773191471664450038690443783267861496075574480322355056989891278521528876258822983859983793464547987615789376914941570921532569535967089026956616958916214976315037459481095116917120939361928842311500078556924334000844773272367901282431316748298029570839923808699552227797913785604826704940726891576400994644016911160843761211449760439498459558130373573356088707963741733778157382153337648405226728211635818590362936644695856815772554671290652176024115704766632662545380218299935315196303249294382781588927646534697546339815141978000285133629105848793208912068583265753574508324662667462553271638452358874129485564173683077614352578908264812773171534767418922828857356785787787995523996186385351659767198226336564315612400305303600546330880664729822776373202986643902970739995754366765059923467734645982148666323141547009991593471730082375471570526210963043846947454873193394408654195774281940590485075981241207394836832002692746737233005250005422785121218368318356565419412938578651282639737283824454627741805996778362830584689492866651446153032914267112328999751971765595042218486899608735465767670837042365088990252646188042989264032381211034158109910324706022104953870944499219125017470411151641960810170925361216253357879605324962050852991887647997970734321970792785595958182322213614560971272915628885863558926096757431629429957895722436397622754504115736473290430519584153701465138483576393131103490562631870748752151495066)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1882543291191418573254948893821156530850327661833949736412923475146494515980908255]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 224 s19 13824 (Replay.Compact.unpack 224 13824 1376886145243393587081906222094294476963542474105247946433870410133410538862343236275029102418595247295046600554727360684017752260963973321732678337981912904408236031599448717648180159423529218511662983223179662355839182230901434641553613198422759025518746714716432599754553436204083740638739272985701730881845195789596158831980859224101915940772065773145874869133114795957228467092614503987713103499815838013930950795480377451763146492499605257623550288859310771631887658744236010954789218549733067308669796994859747593039276873098845459437185217772998406497482652007326225109750750550243723148180172017473826209104265905341867749973408398090080696296044627753693903365711616330000643090882337618619551698998449861567829957849960058962276705242270144080926691280574148810700540569558090098277689824418546601671167132399560561518028049511770237761276444032211505061601819247656174940494142908869940114284762603140545964412095308130277147885978114772502395107418192879757191643925041548111928443022133634925142508916693916123542596521366887159449692156474605560752445476452275095130164527098087824737033966703677413597288466450074478221719168341327494553868873743469939950597174308874177234019051661857)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076843378148415399096142685163846128467343157514342288982024 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14047
  rw [show get s20 14047 = 33471151010841286076843378148415399096142685163846128467343157514342288982024 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076843378148415399096142685163846128467343157514342288982024)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076843378148415399096142685163846128467343157514342288982024 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076843378148415399096142685163846128467343157514342288982024 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=48 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b24,b49,b56,b61,b63,b65,b76,b77,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b24 : total t p u 24 = false := by
    have eq : total t p u 24 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b24 b49 b56 b61 b63 b65 b76 b77 b86 b91 b113 b124 b125 b127
