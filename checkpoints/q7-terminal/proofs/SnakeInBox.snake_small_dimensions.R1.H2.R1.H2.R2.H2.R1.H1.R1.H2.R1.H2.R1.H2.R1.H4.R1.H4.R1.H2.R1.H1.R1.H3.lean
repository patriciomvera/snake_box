import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 18143082831881) (leaf 79715733987337))) (.fork (leaf 44532435656719) (.fork (leaf 44531361882121) (leaf 44532435656717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 64327134912533) (.fork (leaf 47832447000599) (leaf 84114854322197))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48929945329673) (leaf 84118612418581)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4260121)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (leaf 34636831121435) (.fork (leaf 35736342749209) (leaf 35736342749201))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210987) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 34637770743847) (leaf 61026049810471))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638307647519))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4260159)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 802244386511778662864833232900) (leaf 4342085))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 831958574084535202057401466896)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4260177) (leaf 4309329)))) (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211027) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 66528440164439))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 67626206978075))) (.fork (leaf 52232909840411) (.fork (leaf 67626072694811) (leaf 67626072629275))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (leaf 53332287299617)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751244899))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276581) (leaf 4391269)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642281)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4227433)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 61030076637231) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939)))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 66528440377431) (leaf 66528440377399))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4211063) (leaf 4358519)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607277)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4505989) (leaf 4571525))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4505991) (leaf 84122371432583))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 101716168220809) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 1000319631452557347465475424276) (leaf 4473237))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 101717107744919) (leaf 88520954929289)) (.fork (leaf 101715631349909) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 123705863954585) (.fork (leaf 123705863938201) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 95119098552453)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 128105521160359))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015)))) (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619585587) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 106115288719529))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288604825) (.fork (leaf 1089462195056333739223231561784) (leaf 4424121)))) (.fork (.fork (leaf 105016045559963) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (leaf 106115557073053) (.fork (leaf 140200686117051) (leaf 106115691372719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115691421881) (leaf 106115691389105)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 118211393167559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 123709085573325))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622509721))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033)))) (.fork (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003407790235))) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 141304358772959) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 133606166782051)))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 132506789404873)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 128108474212521))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424169) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 140204310192311) (.fork (leaf 1242966761957119472988094644342) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578824415) (leaf 140204310388959)))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002337))))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 98416021889041))) (.fork (leaf 100615045177361) (.fork (leaf 137998441078801) (leaf 138000454344751))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 11274616867) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016))))) :=
  ⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))))) :=
  ⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))) :=
  ⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13690830915) (leaf 13691805772))))) :=
  ⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482315)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 19932512272)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2433171) (leaf 2482323)))) (.fork (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187))) (.fork (leaf 3121315) (.fork (leaf 3285155) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩,⟨(endpointC h 16 1 61 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 24764547112))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 30133256232) (leaf 30938562600)))) (.fork (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 27448950830) (leaf 30133305390)))) (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18859065396) (leaf 19932807220))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 29462265908) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 26 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 24764661814))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 22483042368))))) :=
  ⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31609847872))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 3022915))) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530819) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933003852) (leaf 20201439308)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 21543616588)))) (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428))) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444))))) :=
  ⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 21 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 19933069396) (leaf 20738375764)))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 27449278550))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 25302007920))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨(endpointC h 55 0 26 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 46574649350))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(missingC h 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 7586487) (leaf 7881631)) (.fork (leaf 46843117578) (.fork (leaf 67116753595) (leaf 46977351692)))) (.fork (.fork (leaf 69667201725) (.fork (leaf 47111585806) (leaf 8799247))) (.fork (leaf 72217649855) (.fork (leaf 9094195) (leaf 9110581))))) :=
  ⟨⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))⟩,⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(missingC h 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),⟨(missingC h 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 77184312003) (.fork (leaf 9700477) (leaf 9716863)))) (.fork (.fork (leaf 9995425) (leaf 10011811)) (.fork (leaf 10290373) (.fork (leaf 10306759) (leaf 10585321))))) :=
  ⟨⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10601707) (leaf 48051224604)) (.fork (leaf 10896655) (.fork (leaf 89265382093) (leaf 48185458718)))) (.fork (.fork (leaf 91815830223) (.fork (leaf 11502937) (leaf 48453926946))) (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),(missingC h 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide)),(missingC h 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12420553) (leaf 12715501)) (.fork (leaf 48990863402) (.fork (leaf 106715816667) (leaf 13321783)))) (.fork (.fork (leaf 13616731) (leaf 13911679)) (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩,⟨(missingC h 20 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 49930502200) (leaf 123763548905)) (.fork (leaf 50064736314) (.fork (leaf 15402805) (leaf 126313997035)))) (.fork (.fork (leaf 50198970428) (.fork (leaf 128730211053) (leaf 128864445165))) (.fork (leaf 16009087) (.fork (leaf 16025473) (leaf 16304035))))) :=
  ⟨⟨⟨(missingC h 27 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide))⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide))⟩⟩⟩,⟨⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136113087219) (.fork (leaf 136247321331) (leaf 16910317)))) (.fork (.fork (leaf 16926703) (leaf 17205265)) (.fork (leaf 17221651) (.fork (leaf 17500213) (leaf 17516599))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51138609226) (leaf 17811547)) (.fork (leaf 145912177403) (.fork (leaf 51272843340) (leaf 148462625533)))) (.fork (.fork (leaf 18417829) (.fork (leaf 18712777) (leaf 19007725))) (.fork (leaf 19302673) (.fork (leaf 19597621) (leaf 52078248024))))) :=
  ⟨⟨⟨(missingC h 36 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide)),⟨(missingC h 37 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19892569) (leaf 163094143753)) (.fork (leaf 20187517) (.fork (leaf 20203903) (leaf 20482465)))) (.fork (.fork (leaf 20498851) (leaf 20777413)) (.fork (leaf 20793799) (.fork (leaf 21072361) (leaf 21088747))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21367309) (leaf 21383695)) (.fork (leaf 21662257) (.fork (leaf 21678643) (leaf 53017886822)))) (.fork (.fork (leaf 180007641879) (.fork (leaf 180141875991) (leaf 22268539))) (.fork (leaf 22284925) (.fork (leaf 53286355050) (leaf 184974304027))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),(missingC h 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide)),⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 185108538139) (leaf 22874821)) (.fork (leaf 22891207) (.fork (leaf 23169769) (leaf 23186155)))) (.fork (.fork (leaf 23464717) (leaf 23481103)) (.fork (leaf 23759665) (.fork (leaf 23776051) (leaf 24054613))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 24660895)))) (.fork (.fork (leaf 24955843) (.fork (leaf 25250791) (leaf 25545739))) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(missingC h 58 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))⟩⟩,⟨(missingC h 63 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 18143082831881) (leaf 79715733987337))) (.fork (leaf 44532435656719) (.fork (leaf 44531361882121) (leaf 44532435656717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 64327134912533) (.fork (leaf 47832447000599) (leaf 84114854322197)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 84118612418581)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4260121)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (leaf 34636831121435) (.fork (leaf 35736342749209) (leaf 35736342749201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 34637770743847) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638307647519)))))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4260159)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 802244386511778662864833232900) (leaf 4342085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 831958574084535202057401466896)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4260177) (leaf 4309329)))) (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 66528440164439))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 67626206978075))) (.fork (leaf 52232909840411) (.fork (leaf 67626072694811) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (leaf 53332287299617)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751244899))))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4276581) (leaf 4391269)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642281)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4227433)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 61030076637231) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939)))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 66528440377431) (leaf 66528440377399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4211063) (leaf 4358519)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607277)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4505989) (leaf 4571525))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4505991) (leaf 84122371432583))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 101716168220809) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4489617) (leaf 4506001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 1000319631452557347465475424276) (leaf 4473237))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 101717107744919) (leaf 88520954929289)) (.fork (leaf 101715631349909) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 123705863954585) (.fork (leaf 123705863938201) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 95119098552453)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 128105521160359)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015)))) (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619585587) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288604825) (.fork (leaf 1089462195056333739223231561784) (leaf 4424121)))) (.fork (.fork (leaf 105016045559963) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (leaf 106115557073053) (.fork (leaf 140200686117051) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115691421881) (leaf 106115691389105)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564)))))) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033)))) (.fork (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003407790235))) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 141304358772959) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 133606166782051)))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 132506789404873)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 128108474212521))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278518376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 140204310192311) (.fork (leaf 1242966761957119472988094644342) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578824415) (leaf 140204310388959)))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002337))))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 98416021889041))) (.fork (leaf 100615045177361) (.fork (leaf 137998441078801) (leaf 138000454344751)))))) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 11274616867) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482315)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651)))))) (.fork (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 19932512272)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2433171) (leaf 2482323)))) (.fork (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187))) (.fork (leaf 3121315) (.fork (leaf 3285155) (leaf 3481763)))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 24764547112))))) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 30133256232) (leaf 30938562600)))) (.fork (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 27448950830) (leaf 30133305390)))) (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18859065396) (leaf 19932807220))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 29462265908) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 24764661814))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 22483042368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31609847872))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 3022915))) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3481795)))))) (.fork (.fork (.fork (.fork (leaf 3530819) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20201439308)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 21543616588)))) (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428))) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 19933069396) (leaf 20738375764)))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))))) (.fork (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 27449278550))))) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 25302007920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 46574649350))))) (.fork (.fork (.fork (leaf 7586487) (leaf 7881631)) (.fork (leaf 46843117578) (.fork (leaf 67116753595) (leaf 46977351692)))) (.fork (.fork (leaf 69667201725) (.fork (leaf 47111585806) (leaf 8799247))) (.fork (leaf 72217649855) (.fork (leaf 9094195) (leaf 9110581)))))) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 77184312003) (.fork (leaf 9700477) (leaf 9716863)))) (.fork (.fork (leaf 9995425) (leaf 10011811)) (.fork (leaf 10290373) (.fork (leaf 10306759) (leaf 10585321))))) (.fork (.fork (.fork (leaf 10601707) (leaf 48051224604)) (.fork (leaf 10896655) (.fork (leaf 89265382093) (leaf 48185458718)))) (.fork (.fork (leaf 91815830223) (.fork (leaf 11502937) (leaf 48453926946))) (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12420553) (leaf 12715501)) (.fork (leaf 48990863402) (.fork (leaf 106715816667) (leaf 13321783)))) (.fork (.fork (leaf 13616731) (leaf 13911679)) (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))))) (.fork (.fork (.fork (leaf 49930502200) (leaf 123763548905)) (.fork (leaf 50064736314) (.fork (leaf 15402805) (leaf 126313997035)))) (.fork (.fork (leaf 50198970428) (.fork (leaf 128730211053) (leaf 128864445165))) (.fork (leaf 16009087) (.fork (leaf 16025473) (leaf 16304035)))))) (.fork (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136113087219) (.fork (leaf 136247321331) (leaf 16910317)))) (.fork (.fork (leaf 16926703) (leaf 17205265)) (.fork (leaf 17221651) (.fork (leaf 17500213) (leaf 17516599))))) (.fork (.fork (.fork (leaf 51138609226) (leaf 17811547)) (.fork (leaf 145912177403) (.fork (leaf 51272843340) (leaf 148462625533)))) (.fork (.fork (leaf 18417829) (.fork (leaf 18712777) (leaf 19007725))) (.fork (leaf 19302673) (.fork (leaf 19597621) (leaf 52078248024))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19892569) (leaf 163094143753)) (.fork (leaf 20187517) (.fork (leaf 20203903) (leaf 20482465)))) (.fork (.fork (leaf 20498851) (leaf 20777413)) (.fork (leaf 20793799) (.fork (leaf 21072361) (leaf 21088747))))) (.fork (.fork (.fork (leaf 21367309) (leaf 21383695)) (.fork (leaf 21662257) (.fork (leaf 21678643) (leaf 53017886822)))) (.fork (.fork (leaf 180007641879) (.fork (leaf 180141875991) (leaf 22268539))) (.fork (leaf 22284925) (.fork (leaf 53286355050) (leaf 184974304027)))))) (.fork (.fork (.fork (.fork (leaf 185108538139) (leaf 22874821)) (.fork (leaf 22891207) (.fork (leaf 23169769) (leaf 23186155)))) (.fork (.fork (leaf 23464717) (leaf 23481103)) (.fork (leaf 23759665) (.fork (leaf 23776051) (leaf 24054613))))) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 24660895)))) (.fork (.fork (leaf 24955843) (.fork (leaf 25250791) (leaf 25545739))) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172600616895098206425089,43893531317140859200334999466348547,290172304045878823540396036,29856974738307892275596510602104838,329669314667782341886561420658827857927,249914984625692740376979467474434691080,149555675439302476629079998582422769676,25828090138671026999309,244597423605448176703030374238472605710,249914984625695158228834904699001540627,20690494333762205640413192758431772,2535586541190792238241093783587,3644649027684030516660369002532,305741587804228498985678562294759821349,837276962854,204715715923834479875035254791665913897,2228539930171862519384753442865,2795589178279578608743152335584827031729545696354209435701,43567507215594198805125342282715191,252573765135816230549585931142220648504,2069084283749178021665724448001423702396986,42512821916204311943080085215842363,180786690887057399296261342489443831876,4536095224758256227553485590608,32886730854116157514563312765433374896712696565844,29856974738307891843248747082846296,2177945403340812686520137377560824216293474,204715716399240931661029344854877540595,43567269502090665129625028923592949,3437806266905655774724909987665956028514236267941188858373442914128118,252573765581478272060221599536183152893,20771485298711682736296312020930817,17525824332698954829484502415053060,196739373710084838569004015051107209477,4753999269073820604872522731782,3169205089899514502266808701191,281811994949073091083036218040371122440,139864740105,271180767299607057586199107654264819979,140940972300,145237709069,3644650234838908657026756776206,297766625527204496884829708158133866767,281815159004971260743622292214492958993,3644650234838908665822849798418,252573765135816230549585931148931764499,24989711405599679413259709092335893,35569088025425112076567,42269670743487100654289191162679577,29856974738307892383682901658997018,2951377208353343733151826252059,139865002268,149533528353,212692057483959033993285391561339703586,1110809266122141208188925383613398928855332,29856826167367962444069992996016421,212692057414605377573633345066795798822,3347527697054309484932488565031,129667797289,281811264772426257750606996552715342123,3644632100508856551023087980846,1287211731688800043706501192404475069912759643485245744,3723878398533872701730916634932,28337441763843861025078,8028965252845045479524341615520331845220307257,126832664916853205244809330787647876252404605409563459790885557156083679300133877809680710,187405197771446109934424398,169495393281920125410579043881830453600,736386377008209706149439507448350364704660971127312747,19959772940111325255201796774367600,212692057483959033993285395959386706289,20528096407647412101169656234512755,3169281252668872079474821173620,28162508938491131787766431453910818016634703211801673678168907274785689976,1687921509493019135519189357513169085174139,25962752021863400093072131648688510,26565959848819763745151,25962752021863400093065534578921856,212692057335377215059369014069516308866,2505862677488504301101629575559,6277865074778133471778691914691071778287936474389873987991,196739374185455023761037313553412002206,24016036828635119678110564402598304,265862232723678546680097515606527971745,265862232723678548598829126245079847330,6081445212894939188725347395769815697519941165769330659748,18256159438275757776452968318800299,230707273224119354216828633748599235199629612611922637539405421776758198538669,24015571433298488652639064568369583,3437806266905655735812794269063773977165456228116143456838197112639943,3437806270120120365475826044528742890032084684883087591867271085462000,196735561181581219780415100482062914033,126832664761206923973867954221794139498930167827258708495362889803482165472545853740945919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 80745792761034000610373377348636219748690780585062789853664471926843790583333458482722306961842065146961330787103792140773127303678195621293042211494753391143634620880289792730401314251695595576844048067705540873875927032571458780163209353936269084811499944786261437100906042910964556589090687433490856524673949325070010135375063049401277827459266169757167465629955327534723640119595161749506279099075120158710627019281895197245842785687427364374248939039474825529533916884348887054626648607717439770587264646165589612980011521383781729247293308161767736193837664089277018886847354753813551426728984346257614277013178553110060800628443163158737838797158833073250633399400663879059412089827233044852459750782081864751490623880513229835456123637060886418051441265148644045238047799077948669439474552541085921983413854312889925870596084291001043543204182666987198570140448938463949263285948692719128633507263089038040904041795796894208957036561345690184047153265701885751646611411304779047994058838159923677429012127813111670995413574460565449804897848256959302049676747587243891169265121345429713320076723736985248987841681466836681297626865856448872878540463989357279288956322552396001175583415323878460082592200417143819645640530813606450345463057526693236430108986547138648261947713487116946436088161398128684264364798261629190207174212495019011845562892869007739018982898367932692030650567310629619851815230196419213920478913634751833115339197157049789654391526527579150150828708127588678582810548773076117809872909781666893489190543649389896014156771819975303927068544678303546322811437124032447409809524157791433074806838105278510340360375952700601871153336709727811324412075562992784726983015529931980042664433771579583341083039911552454125924234742687558770355421863366592377397655445966390591866675750277908585978740451965050719468085737777245940121975830824597300173236379683970763219930756278051900592621370341176250938420907567818002807553785003293113923849628426951956867821232218294307278967385930682125068640623093795841974142438686126052164626283656571169087227312244092759246327865059958355933685714912739279954909410269132816237404830315954691973805537093463641775675047940984677900119793241016242233960359993128039152189562773450370776786132432004890626017165063824713084795531059106916285447871989244764307576100587187486745404973520162566424355931350321637080358489653140706787313614560609422051276883606846459236207321828963577243031266820669253611560492324900284453511120209793637683768191206872442447414636241757956600297167974570352359502172628034746858980255017796641908723885745773112691545446553100298030771041858640632401691852775981413252149899435948930449617310197024749149287852951606358858303264732544131439198725288647940039120977500875946571571690873312827088744816802100199019656857001376948207621872842314263724174134852400310566101021620181271888205786152689509140851497871648886710478228887906746191927551212497724463030604401655687478632422893232371487740842699941443713107451859386671356248235301579680775297142767591828133229815815387373309264004418347094890394183937149250669351078782467367639926411899078324525822315587358190790491030066868783186825448438)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [419654085315631803688085237922823971821955105380877074505217249861,28272990842722461588398444473692736324536257479278203349477135084506485319,2177964678688214697677821434983189379027540,1388501611495547285938273101231625453933144,34401264525765547754731697400451685,209004190203027195483829063202642501465242642108880671530757198585,43162096766047774152942870219264773,24989711368122979023220606944547740,28162508938491131787766431453910818016634703211801673678222950470314103740,28162508938491131787766431453910818016634703211801673678313037858172474339,1889953984792354176983561199125070258862484729345526696016469247127897810920707061,28162508938491131787766431453910818016634703211801675596972579907570144248,126832664931689069328718926673503762969877100332299217611328695117510880433022030847579135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 74748524116063241968290312506710010983410500473577956017488407249827784205004295984315701015555243336717707186383682354786009089923123273881100134650252534719977026262335859362182855985915682787945842916220796589520605726582543574281051256970182657130292944531890575237362998177095100303798077439559847785797263420374500770605066873214457149690692015103448151593517833790009928853343646491761872238735162032795914907744191401652962157551950413995491874722778900586509363263751755690297811427090096395693998029880539276770396916055709541109879622936231635427556242046468116006781801038980700188955304521681430152925081930534414284344012203292941654437101574833051753386256012787014321185050628928235745246517023500410913549804977459632716962921797715824114525096419160130622572479665437826250843117401769900912900467655277193106568704641986403764518990882547539648364430106123253315623792706982519164427589905469855642188728119955977941667466388375499927703441679274495972348513362164884855051229011456996102266439994118947347650038970700492030430268952129875838434750942675181368610886912816034693314188352191210224077219115357099420835102762537323513009954585017277349595404364168358063651238070228668727445961587081428339768473651588611038035477850032509491810726023052250320284934114906983996492891162327272574861401272512726114100059204725567347674154778328882001713444490234149429659897927311816257264503810937815172757711882028275507303609082540625562102509714086639225142661079341633274819999187940012264839694747007162420499105495413924708468974312360546507371754497921403152605559715964623427084019146012137703896350886427079193535880438384725541879391472129602853068429058946537806356945181332620233404552929768306608633107696375311774642170209437275807043022115722077027867325610775015798851909563560755334453919795225002603085205040505192657148630612041120390652410261499626827630536995797211512533549336918973254080084960475569834656425907310113121563696397539400685583894443889957305149101631923560027443684431499917097442832460144043351967034515688726842532283784464375982355828704051393149165001819868051913884389830261482921794311315403505375096886960475121592909892829801539528365702012838838873835665367177003382436035677792752206928278491396644939372948511490265366835310231684721926382113178330220400849342995363118301843413881953063345390585467334259217106475479334481382591719999927192196582849200171765912090073238979560440282114727256644439030749792437758624881840001864837598700544002787587090965119567458346872187257286628053415380053484339648578400008328441887268148283866523508215105010140617358968973400904008774102287408454329907399213082964553216160673419578646905464219213450886955049460754601299314246751649192339514263837293200474540941266433471214838420111003264386740191475390168875145051639444)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34887626399937359663897861271524409,43242750948432238402841872903017532,563780949054,30830530399284353119650688324736064,252567355894381476621443718037472711746,4199373111202938668743448073284,3723878398533908730527130326092,38944762048520955705412363075195981,38944762048520955705410162441327696,571203542324484567502328329885951878288578818853729161746222707153394200534044811863701526436492879500370,312389269503778111859021455581239776340,265862475835286759219624245176182510679,265862232723678548598829143839681811545,32454242362093741088905258800256092,2911758290802637286683556648029,4575694797429831507103958144096,38944454997077333360948870497735779,25962752089563983969351706162402406,148459852903,25962682735907564155164629111149673,36348465030176330186136438178845803,34887794776707811614253449079100532,25962752089563983807211123655054457,4912455596463820795857493038223,38944762012252738377101318684677264,319035490543027344110209403124879692949,44542568424457712653901311507502232,40242836246231324181125711494943898,23447356888771741744569669006988447,41945152189828673927506035142104224,204715715923870748239973569215937516708,30830530399281991810323858977592487,30830976061325863755319075577107626,30830976061325863755319076650914989,3268289863133308068728265839790,1137509385371621685994188157317080332076561649256305840,4912454387537965143628763894963,4068701554715565961757007825142562662809619133415869256987771181881532128737793206,30830530399284353119650679734310072,3704068939758483449699226031293,24502874109260193320881697697502399,24502874146735860711267074377716928,200734117808355358642840545602935657668,30506011845625926320801133582652614,24015571422417713554258430401975497,40242836263157024156072184019195084,265862475865002157194043504385235358929,380176407275923842260080016913644009504578146004178131,25962752089563983933327306921514197,30506011845625926320801136804271322,4039058779870813043703557345370095921386187040311705497520423798262851313132279004,32453915510862602248077773164025054,25962752096817538833002882751960289,6779657420543209,2115496342394090,297997407468,346857444592,347394381041,455856723191,484851291384,564317885694,583647597823,632508814593,651838526722,671168238852,671705175301,700161627398,700698563847,759225816332,759762752781,778555528462,779092464911,798422177040,827416745233,42837340469862738669863241236419863,43486615319706200879726026239841562,4061290861004377753224882974491763999694014877367508485815999654392370634023146782,4090933635849130699253317146653988104104451993441912470210100795898396395210970399,45110475893359959425771834543510818,45434994447018386152554990564087075,53581279764539970852,39168001726537340197,49653582334344369446,49689615529409844519,138791064872,138791327017,138791982378,138792113451,138792244524,138793424173,41944676733798531495709248820712750,41944914447302065171209562179835183,5120248157181329974775091893552,139867362609,42269195287456958222492404841289012,145238496565,145237447990,145239020855,145240331576,145236661561,145238627642,145238758715,145240069436,4009416005026060069700139480818114453988744901267061288199568898869480606362146109,4009416005026060097675123173207871816975749924237301513126322656756825551944455486,146312435008,1255007116998648201488962882,40501150779659654467,43780171533839504708,48320354115847918917,48356387310913393990,140938351943,42593713841115384949275560861865289,142011307338,142012093771,142013404492,142014453069,42918232394773811676058716882441550,143087146319,143085049168,143085573458,143086753107,143087277396,143087408469,143087539542,43242988661935772078342186262140247,144159970648,144159577433,144160363866,147384472923,147384997212,147386045789,147384341854,148457952607,148461098336,148459787617,148459918690,4098344329560318907785441997304786767220056249490273241381872323387557889925616997,149531694438,149534315879,149533660520,4127987104405071881788859861856768234617498388534917450702727222780928596695749993,150607009130,150605436267,150606222700,150605370734,4157629879249824799842310341629234976040930481639081210170074606399609412301264239,4157629879249824827817294034018992339027935504609321435096828364286954357883573616,20034295965824783729,15962116633743667954736542513398870060382819133709803496092949847545202,15989079871419933236943293838424254805757466243604075335733780155012467,27313001374957049205,36537499319772714358,36573532514838189431,42269848960903835281478738002482552,43243404621879115461828206064211321,41863963074673623860926996015355258,8762595218031459531729805416699259,42269611266746657269405941041075580,135590018323750283076860014856335922557,43487744333112172858460556668048766,42270799756893072633023721590887807,42595318310551499359806877611464064,44866631331544772338139712624661889,45515668438861625791706024665814402,44866651141003547727387346268788099,44217831937731452542039522345358724,24646544938501084549,1654001337200129182779970950,25979773156997535111,29294747940331787656,33871042882242876809,2275465061998144410688951691,34591785949463451020,35204271100739327373,34401264526974030852492955592594830,40242836246231619887554211526120847,365496944164217735147488438181632051498361561479076330186900769125401804314000,26286993318058866233089087030531473,37159692081219635016118158491751826,28292005697021309206552705764241962270330102891812240422614899757613781336478910420371,30830976061325863755319075576124820,2931508511770125558515583161749,2931520601028285667213412930966,32291636424574613711617968346076567,3169281252668908119266956416408,3169281252668872081673844430233,3169281252668908119269103900058,2852329912262680086762054227355,2852329916837526664636671989148,4437086614293784211702045218205,4437010451524426632295009490334,4437086614293820249297304688031,3723878398533908730527935632800,3723878398533872701730916668833,3723878398533908756916214699426,3723869935610413541557664486819,3763492480381300689683561190820,3723878398533908756920510715301,3644650234838872628229737813414,3327698894432680633322242053543,4753961791930654664802058638760,4753999269073784576075503769001,3327718239459457803828834080170,4912455596463784758257938601387,3941811461496542637806823085484,3307908780684068547398021354925,3307908778618033211142551573934,3307908780684086572792720856495,3406927058127680724413459469744,4357848780225334956892926252465,3723878398533908756920509666738,2931567749578026538715247285683,2931509719957967308410813945268,3446541139975180761164048897461,5051104882929962842485103203766,4575714142308998702820923479479,3565402728330794740662689600952,4753999269073820613670764811705,4753999269073820613670763238842,4575714142308998702820921644475,4575714142308998702819847902652,4575714142308980677426222142909,4753999269073820613668615755198,4199315081582879438439014733247,4199373110022220940639400629696,4199373111202938668743985862081,4912455596463820795851050587586,4971867047828477891952378582467,280485769175771770241790212776003835332,4833217762395335503453114078661,4437086614293820240499064182214,4437086614293820249297305212359,4437086614293820249295157204424,3169281252668908119269104424393,3644650234838908665829293299146,3644650234838908665829292250571,3307908780684086572791647114700,3149471793893482829642153792973,2931567749577900431328611145166,2931567749578026538715785074127,2931567749578026538715784156624,2931567748397308810611199841745,4496476307207549781085215987154,34400878289681773813847194585011667,29856826167367962444069992995919316,24014927634359034497631122274653653,24015571433298488742719854550980054,24015571433298488598595869039924695,34400789156790314666822143133881816,4437085405367964597072870512089,305740695368295163999969028906449016282,25962722379003041012127721604519387,25962722369331634563314672255538652,37321971173552990736608852999280093,40242836246231324739633639013783006,4199373111055364716153771660767,24015403004544226530929624579446240,4753981135186526394226968139233,30506011848043778176238358955202018,29856964829951874786206165306414563,30506011840789484866328297576568292,244597423605431251003163463579737822693,36348613619248818930118715507742182,135596834243425440452749669618531964391,980096303299369373084565040304934219290088,1039013189723844193661941186471077232998225716763018729982196997826810628698500275106533021161,157130338340917974085266258838436898182709917423082,1287202962678927056298359362745851655836206944544626155,175400714450346771851381695739424308123924785665516,59459674890208201036099136939375703364598566099826459122177517,1039013190270360638160902361374271463484119890659788066024111430423601601926960710198165411311,354244615838900883189965544579389298161,303082807254490927556011996220332709362,2896563935180329289225474785376220488996339,36997412994932236559161740448929268,2341300877963929563555027906908830953805301,30506011845625926320801142173079030,353584789282056866021444330250694628856,303081509170366728758077727072353261049,297762730957926502660739688002582124026,33330803136229916358713408103567873333736399979057084910038602108815068086958567101947,108163253709872121097190598311940256327146248869374,252567355894381475883573900113509258751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 69355414938300739621477308534193550942664327094885823380950977282462102049830760950557827240679859202284779836062965051128641937762570858792724331686238427447421500031040333051197737883907226519202077308593282278184936105404382140088690206339119452374812303383465104097365655800468239058677630955374168817379946450829164303650878581820275581991570552964187493391752593004421211700109409249682702210954228136732287473172611761631538619537610606997763258631661484754637715641635421858462421334896660408167145440102518335705432103607428542946200503404022678479319790160797779662168552305965055432312507612507470967776498902381673859330124202703202791348013455443151674595788757177915448214704186899244011078834255260497940359963012833258508625640323999967091735377205152866395649767405844067794949929873501949063583303516178602585436113399842850097027069479350853710501474570314857468394099081132751239023154152061874817140832379215557066681665720198505685680912809560668441495246689208523444911882770851189946496311845059702416334243724929601819274817733468170397466411200454783675844371267219106562944240241607543531053016210226039183609352103052644414915749327693864185371852399906010476700347403148050211120784504430805167384051786367920815212680414703675599154690673301781359260464444166377201747768153563781609138805714059956671348556737348916540508862514156479967391677704941465044865693301379634175990629756816624249073918174170335296963179290094049713568362661672610344227375263991522558278091618860164866538953625887003059331146747980114434636663197916953012491759983582011847613514476287042340319732854696365792541160054310694101903803145267736077776822311181409766706775400136293818625890495759482907933280041615634912497029540550348736060626538558644521757604343075129993112027938277937990299457620110819584763458565153813638556245583977317538334631952991618863924724628912140138415611231137625485829489370316217432426291269400913469988134514638413697153256286930281088578401275593250842999560410842228798019473540673436466207445764370848197607445647737993207831563212376806210631592198579253749620215362391053322154844855275345217509094094594902598776965430674277790312446445555806971670266698486198407266759205040895975174292067737159759516207298685017638430573072485983256940072592554768083508514863715182815198379945646977637930431927900611851863329157010620006367021222813903004437735036719313426095785472909026658473889174898069735281996948087766666585129761004525553057948419862667495637192745623461191990054918002477495323199839080321855900895847923649925869001477556217724600201733358393416494195819526354731985622791233663079057381951291519783312785271937469178217050832137862882500425917342790746540540325189867247846315248756281071041812924189690272105426347720749381111001053750195569737094343124561225108354263140051537711981607083159579290474782330075351148706836129986389898953224513609240274392696909329814584362544096952762652644887083952822779188055855912952489509897837237345629048955890160638021621028518308736272460588692231412603107269298936652211318201126545051486251887908370028450452439201774468832060206206020193465005647520315459191226189514465629581987489660131155634554918807925454377218084999786189239245351662022737031232044565669010610211891515500351550822252851719327246142808886816784342988234506031969741091887731308322255907069001108512922496606133179971403739323654259186096971837602834632009153606531451698984581504456772053351122843752636592762226174616784381670765889368819341259439787824814518781739708627348183962605314881026154898115763468849565351187616752650240843886060021697398905054737961011638843580069543681379924062085850632380919791917527994751083106603623836733913856943604351548372564731577493648084827214209070295377714119142560049912840305372279367633380350085555083001218183077739375466234565810146037076230492122349076011948785676330241309798385181629968744268149542335287577264148250402574403860033400957822706932064876153609810567885641118534025902936461666230111747501158500917536878208654230374869673946554884213337790850879339283954907525141401698246342247143654356006267995241828036315948091444986835267027881163797730047487334222532289478719589755877806965078696407879525414156345447780433675744)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30830976061325863755319075576911360,252563705030931376126233574522846287362,4009416005026060069700139480818117011928831562131872875118486081089826985998718468,7239232804119049745371730425634590856876680098575943128531986326590989,147926982216577347563930147144464569272878877681032543579262653400480674425485814068820007898175673873,265862395022569459364706811967606887956,30506011840787713996911619969029653,305740289611161948329642283204863235607,69726994880062242520714928910417189211928819077262945044487702419313385143341686078570586937344038426,303081428020921273522829946884962129435,60517949774926568943963750732543368700057237604245040173267605445575874077,30830530399283615249872336041448991,305740289611161949215212099532488087073,789934597633484797217825727015686499771841836015422750569937671718,212690516020761455292052988652118087209,4753999269073712500876392699434,281811670430531522800075408498838902315,1341079759840499971006083916684386130050996685400184364,30506011845625926573037897893189165,25962752094399687247816819930994222,25962752094399687247816819124770351,1436853423636523942230274209226442513237515163789596208,2341268975356205881830385713793776831862321,25962752094407951443202838046873138,329669314667782341296265610299314705971,3961659608259324773984574412340,4068701554715565961757007825142562662809619138068491810306236735186850991704544821,38944762048520955687397962955101750,30506011840787713978897221459547703,4157629879249824799842310341629234976040930486291703763488540159704928275268015673,37484091789007808107531414598555195,25962752094399687139712835882325564,41378651200962255605644567039120958,34059303970814564760308206318626713878372492431396542172927334728272322841965644650049,200727544564406592507241439458740344388,3401739120708624704092222643882277676561789044712019833047249255883297447594071621,24015403003335005581424214561461832,204715715923870747649659740058528388682,24015403003335005581428613681813067,36997412994932088985341109347817037,24989711445502495691966087917868622,32453885830526723783090145503745616,34238985495089327422093531833013841,37159860451945310204367207345002067,4090933635849130704190634655456627023936877237294074982483550878201121864471189077,369546073282943220349425811689477051992,41964343434077515671583358318487119015909215471751606002810431728223852121,751327671079381300143742187551609514912241527158019678,36348613619248819002193903611188832,34401264547527393225536329593558625,303082807254484882779267842521732224611,29856974740725743986881163159967334,36348613619248819020188510105638506,4575714142308980684023291909743,116933333724601831631168808249794883836862996289136,305741587804222453913786439643521488499,2931567749430452586125570872949,168821191800840131848027118312841203506587338118776,2482843722555726864727908406820889285629563,38944762048520955777467757552998013,24015571422418008684149211246237310,14274088619337943802709810804857961074669164161,30506011845625926573037906215736963,5051104882929818692104062998148,3723878398533350242383841367686,30830530399284353209722672281720455,30831451430300949431462811024135816,25962752021863252519134941309998730,29856974723799896564157659196331660,2931567749430542671314674816655,4912455596463820727671933408915,2931567750906282192812317611668,40242836246230734317731287641003672,40242836263157024156074383580239513,30506011845625926320798943149823643,38944762012251852897356984680978076,43163374320168316665386566115464861,23366871025125746707152700604683935,1595459959802725429652189596414422045134519129371416225,265862476172014912385984982352971142819,4068701554715565961757007825142565220749705794280680843906688364101878508374365861,446096283949101959950210728,353583896776798888393265819896591226538,1030085803425866628615685379757,1039013190270375465882029793754811321955317549201494102306113041723633025093886994488321545902,4009416005026060069700139480818114453988744905919683841518034452174799469328897712,19148843016445345784024781799429811,271177440806128794813758718816857888436,14274088589428934525289160130143254015496197813,225985959905795665316196373805097719479,86177519288,2809445002215629235216321653933307723126457,4282233123276535247531950838859133605558687418,343615741612568149783125404800753407677,180791640716103037802978328794078910143,54886124755945468893458896682167749818516146507361006358035161340083345090,3644641772358171363418626856644,36348613544294975266037752501409477,281815158995067740429339287423123101382,281815158995070158871328370235706611399,150114232941360359488347135245639182451218040909947329610549133562961375635124446601571206236558759627,507523178619363378887000774124662472661246396684487864889470735114738020554445,7405832655303098032862185503273322958962461807224272721614,29856945013239396436858044321011407,204715715923878005484186006542571312848,25962752096817538851017280993007314,212686865177196978851373818865549481683,200727545634048443732645679314963470037,303083537579696611560004540344373090008,25962752096817538850997489246410458,30506011840789780536655439535544027,30506011845625926573000522282571484,34400789156790462168706140703266528,34401353679210074144911539691099875,29856945013238510993142506262533860,29856974738307892383735677410907878,354244615769565360657607717522465986280,281815159054502161532197105640876185321,24016086405474498940258565040117483,24015403015424706445376282910922477,29856974738307892383735682780534511,3704068939758213198527815980788,291121621264178891503251327662302107382,3723869935610413561348873787128,29856964829951874786206165037913853,3763488853013491957046961411838,25962752021862366931282223063635712,353584464743682867896637870471059150596,11280538132163766671033091220603819863560642821651993859847,3644650234838872628229469378318,29856974723800044570455812294874895,24015571421209230582608956893566737,1644360048722452538103547617197176958424851,29856974738307892383735677411694356,206045106139284562441307294615890335512,25962742186043669632272908510730009,24015016763624011405781651561879323,1685199085051895914015898220603048354278323534860921597487499572254495,252563705030939839788697532302248220448,25962752089563983933305310782461733,19179936792281078902017630059181272559915538214,157130338433510667773913501818234581623533955618601,40242836263157024156133766066607914,3453613976687171534003015840361567659952405138160673879713732880568088540439025451,200732819070525075807874669437497317164,24989711416483701102559725712348974,329669314667782341296247591502758713135,24015403004542750683297541253535537,487093656700585582887724140701718902263125542491391062947515176754,34015796365306568331155399677399098977266044619494272693259594589257439029,24014927634359919941346655232825143,40242836263157023633650230003930936,180789044280397931634582743388680099642,25962722379003041012121123461011259,252567355864666079237446325994346944316,57868744179562830861597193530148325863003932300853175597429772981887113022,25962752079892577412450068075026239,3723869935315211557992236619586,4157629879249824799842310341629237533981017142503892797088991788619955791937836868,348267877318712142683245419468543039302,29856974733472189069193388112516935,24016086481648780129022466124453704,351586159847331051444157930458828609353,29856974723800044570455812831876939,353583896776796470836774495817057769293,126832664798284822614446920243604902527634109823106852814998811317889081728004884557895502,212686864563100137711684613937781184335,359053624936848659371366226,455767690506018993347860310,2703702151933648721566110947159,384494083804714921249456602552931570567147037652676694337548910112178334766937,281815159173344404860799690075618580314,196739779833645886687998519554443843421,2931567749135250637747737106270,36348613544294680064089377620137824,36348613619248819020206098801792866,24015571433298341168771663995901796,271179956003212031039719917882912282471,30506011840789485334709255087101800,271180037271499730046202059476307810156,136927035279870138867442555879521949553,204715715923878001794891252588375316362,2177924134394696958790757577728824579725195,36347989616469513300632327317919630,29857420400348812579478538015905679,886073374391272427328570684659416062858745456762591125,40242836246231324739686423089125270,22068687851210498055109441380161431,1137511577891686624730932940520992638815472457087588248,22124778551110341348594926967725187027143399326,38944762012252443193167342312888223,19180949483904284944765470248493539027223746465,4912455596463820795849171539908,19983809010063978008470333803460376989959362508,481302395789063391247842778750925999636317164992543358926863378614856848611280,1592496034794543162747830597651944646410097406952675282,181246185809012860846400984835934952094240628709343,2700778631646068291820592459300206359779305,763336833646589120669459965638895888398153098827569139,269412849394183482057630422354510742272736904391792629,36348613544294975410161736666748919,11374643328951330288640139217464959922567649279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 56805813950105984305484339018195164474852575210365427403341642884212261534533611634253726854824100088719399494337329101510467779881776867165997835727175235518471385122133912177005389130068822796169865920184107462804286759972066365050302697567159849726316485200781127467164008440690654245673923700013626225915740027368625535883571375974691313692325383519044751922782831838194654509027452369579692655986487355370366869352898143413983490138441115252623938625441867080220233195540238872262507037354490648698778565852712227220629309016183880276156634366316696454170016592786191611983415728669455492018074661415451300666858519493063367246338711081988461009026317385630141706803492256635439319944145859345190065336695036975855345213400677413043150909249356510894895362309988698066847738988674890312746269145880911059948982539342407560290872305670175622270388321853732223685810990430132210309999567570030813121513563920115403191591194573023598362709834561525905765275693979615955843481302903526001119493023591754769628787290998999580335517658403633657502201925930155147813268217877959295306296602139252059749334949888936791741773412805536335913796330384663613421994213581419952613206529915522286100930070741012622385467711959085744551552241616372263007674397682972528671734129429956092544281088460961358627150526736499522629913077726462644584848919834248422913939556449655743852169531887658824570526087348719436764950117697810017083864167046927196508953247494421827433333244577898695761706215756112704259697392552122549072125527230139681534724818042953729686884266186121297058612370655467519160334108521158026479979289326002896891006456048744440924321307369838801330599329871369910811432102476669279359764413967406001436777117832063031561494397762113257483448248353123262350702651045135222263381225431231945892755947577420838821830015075782168933067101972770863989168032416339466778452651094826144850118787251155156844417910126532953610510277487014750792595020717634358636223334527996864425656621145428676888813585151179958445922642544257562544933281523983767402280001366847417251427548309732071501847858750233568769173484971877219972864305957883310125389414238369732545224475038593357816860295124742704104512976648580467190513491922660414497425957276242053540292436164998514565185012195456313871047658785702478834658653952510206666690469727484044258002545791035512812198827727063333445282603188249877023415862170720206244642479875919581130365889463211967488214105430798840723738634656403125339853022576827810432385405211359985747035469601327798071129344865940061288254085516872641974402044389820911197332379281524171621813651260284748355601876797054481510815697121200259490223051471626067687296680191187112494659741995118616300463711367433951601848591740443851860568139079974253235287506542861590160075337572712094220078239138439197725959709840459980497827926859291003910080897090288134388243982275672751253500033803964813867631684163516377570175927823097786467890651212703720199876088249098537326041322050843731870198084652236810769997221700408503654466060401400028895598048161398965998992042509139059513404720687972147125088125138500329073000122484494648270150918767304175414493612640016143865519407333951702059735699782866075867441811229127346973791433191842075892219650266486480496810942864613671160595932985341720989835872663042725806230361115001498321571509051061527157407543558511591768458193830744621126462413215523367209072831264600644310904996414240314725601518068813093856362246955947358320551030392047085553789526687074992535320466999986289585353964875000085224970069090914096187730702654560192255087730354370712320663824865990419304979947984210916071822070870487303573981675527602528)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348603679460730058631044003567733,51226667755379573362886376456654471428055077792077582820284546,126832664761211449421623679989145170043728725190798184812279906961280594323547396863596675,30505942510102213065038216379013253,249905005610828589575067463879359109255,204715715923878001794837172006498736264,2901971892952276043554826052449351789287561,147224191945061056274343712878947441923602735651629886804479729679193649176451910375413903,246647432764916420303001744,200732819238886146457214738907034753169,34400957517844730800042557158234258,281815158925738261787795402014312208531,30506011840789780482614431218178197,18912295192096082974815178948277834078835972246,147921341859509855069545695861062100000385732740327309163031077981348705351964612255203235044359837849,303082807343626238195071916825347627170,3169277634155644630609611987116,24015571422419484441680709083732164,3169272790188170816862733473990,51226667755379572783028881694395149930723267324345463943043279,1287211731688832716795495031873921153460197619800643792,157130338079581116289985518898565199675111931025618,271180036964461581656105927390750480596,33103031826998123924542678257801429,14274088619337943802720691137234492737241520342,38944762048520955543267370710374615,40242836246231324739686415571917017,329669314667782341886867595063940651233,93547479394381155862577188950313625508490111129830,246647432764916420303001855,3644646608061341673967591004424,28272990799933718226351034398259433134582727287811105994503810916284471707,3437763479568953018274386372736882672861970687387662764427330323585450,3437763479568953018274386372753217555702171543940318914282919873845679,3437763479568953018274386372753217555702171518548301675658246612949427,40242826342710420034693485685021109,51226667755379572783028876375211497274769768914761357824465336,169496123933977042472071858547544463802,2050485478178605234064011557280214745137167146277632223257745568879282050676310447952737181250309175824333494126832123689825122467924907354338332064980824509759836733501658172144774910012741607215249998133442011399002623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 844620001899482713792871635150150225944104487400155792443935241027029765300384999183854506472684145588644955610365347343475310802262196048095837996452730404466357548601026882773726036298046076245048853989562955434090632240352053419719520713427268588282598244599057120022200352022291309844512841174974383435081317692022718781081068192406809615682811798986617007943547021001334795680068436834074194392129361552684747849193224570670247335048385527613479097324095973833516219067666615331090892523791545071891189510027190086994177252058006358540452589282213455495028831838473027531536018564683946100767361583792275969739184662291726878335995680792031580593398565558187773273674680588218966791730294030475447171711089353220231917459837256703430631833950342411437927899216040081249063249936989226962906822563278692199960315423379665721634094994277675465547482525150243848622302197782540458108846329675773431700528587635812292603311353585466584058292628815611829932187614248335647990827436504780004757947549086316930545636357361241666790270974259993619967924568767756475485049417992104991839873476707891690787164095125866643777143769709935032816746845437948331680425472387466459409164710664377430098682721509542068896457457567492541415698007266954148143857745544296086549851139217044317343817348522703226895019007453087658525392610068897171908055747460461516402745272282508550315036507868199707727714310124499308976853370184531188093326731380351761122212137546895865108454692014953525415985597222827334599944951543443259787770339163716902960177077173361845421236293462924350678468665227814097537958728550257282933778457179938185155444117471453831079112292597234576656536500907251588533987613504175327847604230406393627387083108352673029548979827016884892580843839806759608978220800729412969438994995073922480872546104858359349230115568169795244504467376950780121767738706934442020311057340715150096942633452801024974623901344548936138955197453008097053310877538373156897824438204153868536855338355511093161866926799661593938911273747573249835800209347932564692114272729703482491470641577173044863857671549474281518244364863555309133140407911655179397495998868733300953471794830766839563492977533146533755355861147569742452598516712455736948585995695760114485593592715419370141714825867628180836030883419566212763593868446869324966317178933129596280293038039624991115244153294298708200725168361927723586022763339863203363477014050108389926548455019548546910405236279141526237820340814088501824013404793271250088204927357806941339693892109211325720580001941071197792150893009401421029275699042970124204888829195635777795369422685166133695755716887024526488982473220676075024367091580836490124869358092978349448238059967395058028590642271946263293833792784050545839099590040952540651862046321132676397165668329053073300387724211041496165435224884116133499534992656878602304423748958702752960752295956785916629588230191905840510555938)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1039000258044784015265567554310196439432916743597438831066296718189807190265023603148731816768,38944752108732128964166139625085808,1742442454764204881596593097510663636949915,126832664776050025063624501585201222837881212635463302317019522923938314788259173545122719,30506011840787713996911622384950176,1101598103331327233380693813684216313742236358567828390,38944762012252738250985124949433255,2874765256281948936106044741713923188005800,265862394705648344612942549387177368497,1039000258166223063061691895235487229429359537204283386092690001949832311968813057638043589563,265862475835275876673440246468148993011,126832664776050025063624501585201222837885232032585795049166606402331868336323784456903673,51226667755379572783028876375536055469109215348418286698208251,18198584233457252482890250424944649179813911548,502413911824829698718305806770798025346038059437450616798853887969176653464981963149580255648540338641147250797386751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 256085504609328483030101595368030027712793334969377113455622052201216433879452201797920155007878769775966381662051668324424583381817356231960096423573438368151896652268269914969397765623075118719507440782746252817398231274228006602600350697903353544203928070797036101906759689763706063128527798115929616945310053513586166855884741774506419256923443407669723184114703407284748574876811878196651485005637971629565198854944106492097610738031610255713673273292077829915540617595543916436056097382641486941803587207090449375311358154784576536428124013292755942754825505428691800165390905689269669732309276269322088787871896545158334214608332092631774767265852138868184025176383752158877491072601834381171743009773130263257988255963552676187888829224141983932539949045389170578862920631473770970559050309879171339032067430378674616135857605405563357843788897147328589373082193679022607403535228864712443461358597104976681550219062458273837717841369153736635082194884232351769876391013998511444239606769679767408144699346897640172726916511623238428744214832434246798689343440412858608323982275383345017517728020787257336029221133173710649899501401179188226073312847614215747797298062672921720221714552670576421032101105771511011481971753577153743078891775281929750395754430268888674059809342144809832184554811352133870158253028715722914971660456642278129966373658568438749454598011552135139553579293007143017961976087614285801597133527612624495879339020681822255918890348518023542679692268270533430811551891255836618868626459989164770246322469625224484129337013613884790224456563178123686901376690045402765285929370382894206139697797497748364899825617038557806953512422470159431030605966963900305408540016135830576482204138921734147384608995403349621090681806284955635337163067804342094642269080602684666500773241041551098201624678544899261251257847786993762910138121682894633870411199982174376220706589280243138506672117130102125321959078272356216736778888426957259489855883486026532330857609015564048924515248011180628355991752396790193690312546097420569398592819767526207264381941289602698642019938181324969296569419456849568471914603900045234099896763807813669492495034666344722179298091348311550523950351757618885541522454416783134669211986389264895615055602536171174082387955930627456298063216144730535319246305984978677777943450386032439812868753532679425201462426602591078265038181890716125920935478743219058784477728222551595586686591230852233054156967824059162442599700901427556751533529199247054445269523570069703853049074457621316308884989464869425124368603762098538309562288055174506589745301528440001890923059302814645599950147858316733731293461632611233244353941954529141791974957076056683860044340221289316477683018761864827347030548189028217129685064333416664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [271180036954558061341822885191557487953,15482503024420169075149475291162258647202296464289953896120547231926063816926168194429,271179956003212031039557772898600754558,30505982130226771129770626296585600,354244615838900884223001227105633672577,41378651200962255371417799433362823,30505982130228837633523022038736269,204715716399240931513455381269547982223,2918342006501010074058212544765454460198288,297767842768886324823232579614715321745,30505942510100884917547477791120786,1005799587227802531683960924766967008064160680210865555,2814859607507362968965365026380577339710868,108524258173145935311373692187889221404084943297955,305741587804222453913786512211288923556,271180037271470711399096540311254212006,10397712944839732758694814219043663098028578043409517878696,36997412994931793837440328041504170,4039058779870813043703557517042523765548417442423890700961013589103177089085250988,359086538053597608091557296,200732819238884918937041060379077352884,1030352308396678145750697526672746645806747159701562726571602580778984689852226193260157499912663324532149,4536115777825355249546074103222,54455112777958980427191,6699966400872249620778441155858336806575305006907645882706146820005304,27422946905149826026989546490666426,23853123972658047252902510973787579,203386325559850936588295129537867521468,36835133924361464179372770690440637,2931588309728765365812755439039,3169277632975053047279622987200,3169277634155644652601455582659,3169281252668745956693143199172,2931508511770089520916028693957,3644646608061449813135206030790,3644650234838854558846250687943,29856974723800044120025480812862920,3723874771756197649870732565961,36348613619248818930112118437977546,32453915507237153225034192329907659,5199488416333533050810229988812,5308427139790646515001352920525,5476886125610784634690838175182,32453905642403350847595833983245775,5556111869978225804651614346704,5159874335076400882013458013649,5476883707463961467058070396370,5397684562711358952885683887571,5159816296010221388152397012436,5278658539781617894542712937941,24502874092334789106400322591858134,126832664827926692612552465057960366449623724267760510535089651301620555416300198471048663,4199313872657059819408840695256,36348613544294975211994556972965337,2931588308253061875310080957915,29856905399157844589160423312760285,3723869935315211555790528486878,2700778631646068283358111721997798110305759,30505982130228099313362727255842272,204715715923878000761675388690687991265,1742442458415207008784862849239884879928802,11280538132163766671033091220603794473461703446645128142307,22124778541139265240039182719230334229374475748,163706025371154781616953599482190788302644208737766,18057492946359539497550066790095772616318197847256491542775471895774103149115191810081840359185895,32887310717063413337113088666322112093838343511530,18724300374933951300008911506705425991518973462803702522003029432601242003337957978508670378974699,7064055685981790876659813663348184309367572741104573453856631427505647,5729408320854826588170428612725630101431892267533940359521741829479920,43829788191502278696433,55635704398676391730674,330041766593454182076882419,26773830569670458128924066040618484,8762595218031459423623622881811957,41945072953197184699051416328707574,3169280052007283877461758483959,3169281252668782003083959246328,30173966186363106712840617184221398705478750135850048845235967666835315798471084613113,1039013190027549266857549197607079372871534707564678621261327414555788535642331693034283376122,1742442454764274234044086929946928127188475,150114232941360359488347137057540941741264505924858197956652654780968927139876282481818708991100231164,11770942771933746280095456149244055910325951070280915262973,110355506171332270396682402819027104447519955099134,107872386159347065404812297706829627713147262336835170689195519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4953172618658417767604982260653354091134659947818817734971683613210419269313139393902839625320118605615928216445320912779789215617866239430970193614344336105699017381676234954100471573104338626132861343468887317262248073970921702313843738733952402233496429779841744840805317782175015825583284787384281827731984491682516824942114408883431554013814149038699235200777932073592509296799677418766534808866917790091463873625563164313110430771839187554002594952430616771865232496433753462868406720121575566247728087050252896118361006281801048590081810658753614341232712462515814115131032145930820054988092320789766665968912769762124517674594735971676376194752865594328710411774495385676587108405312245857253522795468976388281903175081191328745721487501419757904270985979326606764140368564411583665271417608186565745006258494831893197633072060241638403324980536613931406899858469936068008841865950529605472500489701868826738710245215344176510189312091836902360574112106742836675041342403171028155053865448723400527982846141941003364116868943434910312677585697799529038199131263370476990416812254988716170144550450036464397180287036177236733356911754638109060701050928681064445759431203113535274935367529340657233400419685474772524950161949008880802279784358750281424685756645696163915442449405481105975745909349962256729231442886256962062955608929622515754061550960196293858943117573018565716454423406838428409800911205154453989539314191546456603695784185326463678842772637401564289441569951428893302090123242351911835163426817442674943528487213990530433777742059582014472150815426720756618011539744430535262305398669772464415973774915943145229134346928455992173035146386623451933476601419761330823233626521765304788256173414546235138160356367250292473710020373181765996569418529461760524003395324016290160236739746757468914002494715478454563872092521214658720531817797913592401794166855884719538812521064849729796132708994302523766248356441154528821251070191382644441234993257760963269695734046083381016512618046209713730698499761223395279384414359280302137263764174949154843271649115142781356011160625743271139682523434010269652641224320983530084106294401734709034779836075507696928472536417300418296473181028188498892392560285266101494560250503835033036855662730476193654085322682460851809864927008550858058255278067207268320697875200935387862279202734361715231480438336158944779654769068266501465110497616323357205154064856518178103797200376532770869890416537638215875615809564105453063308736633694445644984490299663497229800479057039040695736038278802013420532835817698598600122247873373571384070057286065218205667173006340636031037734664342077255125868678562517186536775459203825772119590972404069804033838896463831041015336456761898965419289747279320001068447448839735289859508758867277042378723821519473238965799618195232580139286182136246930009343709130237749634123219691186609853962256669000595399291352162630572165030201491283840536509969014908734061780518022551844181672067231795901432576141684466521894102897155995684652628626104000520954271977294376582613823318750201570523179423025873438587712571177463797459196400735618544994221496581227025)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37484250253795317373506799905512962,18057492946359539445653499021902243149882256933326434927629972922963263264441145736858965879725571,3683345481733993382455020222611265602706716604361532069527805336856215826953936390,122688413191,1043089252548136685860439427038949618366505667710231359016641441655336990160462403721499254281,24989711405600417246976269611572748,40242826342710419674392322165349902,22124778541139265240039182719212319830864993807,24015571433298341060680873818594832,24096740695467087333124574486208018,388070205934956382462778901,239227959216139936677304200725794180611704243719638899743389496290222894980230765241343514,265865153430275555696502343447651556892,30506011840789337598651277476896286,18057492946359539497550066790095772616920922222477810040859320515494683704420822056103580704087586,5279133646005376947520297606693,38944613459447138651717396495080999,101209906728,696981374021534851088436015905430244171306,297767842154864438412470994213272985131,1379954972642601642781736483870731659884314607886048821,2901971893439123215611988925883110001843766,40242836246231324613532849448197790,244591987919674398055284643804702351008,229281494487946013085415637652324222932425899168290450401668887848581310622711905485495981,68035915874390269927117,194752810016266524443935567457752660329108041113299,126832664879801548590748792615574569738326596960557835274448410054239878105115642334125780,2221506864029813853147691788967612498321109,99063209686,26043881732822559079732126999650008,38944762048520955777485337659219674,1878274002845209279558795142439767227731705075209344390633800100678231127405746087461037448933,417060608902721624565222971788492113932202403284149997174088483426271032155884,4565833596455534838465156259565,25962682755250377395092883033857922,15386820631307650839057866564866707576691840622727766507145308879713091926594524563598059054931967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 878030271106568117572454679052543547187714488004128972176783354221991573688932517177545490582035966212039862728735508341107590316540655864820742269144759391778470469441719061336050215094796313156432312987394424537150974021231019444652361416634170266023950468800705133177043900896155671124197852750846645727578983700492798755409446270621449323403872721415625872654613585845237386060264550727580067582431098628429857188197687267544155570924432414963446016106505598758819752774834899267607228287024139295118980908578762919335098720832497676684425283489799308521810888653138673263625279215995398996985358709041639531282383908819477204683164190894566800623320984163508657475818964919380988493656923332099774122365119789549969404808444663794242851425456882736288847280466583199269141255959413803622269893933260657901136563446875902220027084467911877245336837705624322095899448234716428800224546305193596836838514572054331882531729982737766576974557913479114738371438928954267960621377924889979502082962289197534264997599256678391551905658288124527079191727576421962377660925689876250032385877451160494857924300421859092182901332259665802166519561391136964863819398891991688003181544967608726062356138090884676588659793122985163730462563905625215345023594246287388022784690407018838032714552818698368052546935805569033658244371937611205738166070869670525331405716866099006626709804537136415623370248824013202008240113304653442962352520042224535212670112928096115327561961468093827119050558506821261995759472073378393762665904940971754804752105713482984335049682607067341141021001870724620974799518159292171879570144641754786046085579420819227617755032352019477041210560446375943314584830109761752082600168349350097417065199842221203616064950620643297500892645336482169844786712927470338072611063051481211116782629511393041198448254852318444132160883705762333227121716312872972557035592328367452049904652465032211209076909993187611682836179585717407580103609641002111567208251385945322122929665370564185004214613064019958739467898601752373781814004014146642396671437473820154891964752213180005315416353372425905160842655468888848031284859052656874020459678887384280351182202978892016688605912538339145542494325522032952759026543339555918293076838911145009031449686820948418003982808636999908556298812279151230544741556124594580852809297000450418387389327418409989977973403013500597607624503388804003994940308758452392678001062050379426688670911496992643407426506844469851505364031252918311571538178309397329669298499593820804322951007849500762066358594991755371683199855890571077687433204386042707012119553043607818305205144398627401392200384718597076547257173377535990178446056335480480098721432082111456571294122493647209696423610064063466027042681798942191246252760490867168270046925370563066515892368206404428156375397734032450786538913941566815703397521494155116303039218416908222)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [16554938541577748509902753211105716055129837633771991823853233062702837161420029793323588058718213,126832664776050026057476003498026394842425508538054026047814572875724922893826835729195032,6214687360863538104474434884291983454449836407301915578046281835520077,10385623761770341198625959405953103,269079859361377182567475481135289877690687247362569445943336359606826607134154792564596817,3416560508131001149129246497771759739964827873979182403019520340729762508462006367,126832664776050024732057585977101518411345007870238860995535442956564985641951083844706402,1878274002845209276844696871509738618868276461207289887718335157296684099838572816919411728494,1211811276566027278725647994653766736251726263465666556160524883351079992212866604291847683382564056735858,126832664776050026941142181989241144677050430665173190867021275544280729641279322262184051,126832664776050026940899507912234622065986464116390223918960468850666752166997036716105844,126832664776050026941061302149239692757666429619912131975000364111013107923836011431436405,126832664776050025615764209328446325832666797140975829422443976939587329961590464310255734,126832664879810595068792020613977282537799924416919843515824997488138155073915864590950519,15482503024420169142549341959038858133869834181839030580213408288277495019685193818232,126832664776050025615764209328446325832666797140975829422443976939587329961590464310255737,125775428271074399183126646861475861731721207114023552869525484614178299188846756462918170834660073594,1039013189845401818891260252218717784820451572410162693296862076950491826833513217931851440251,1039013189845401820700069907819060056851427769960090560125388640719831369207400765948166250620,1039013190331083868762869079420794139092302333405215302239964690457543419188566552484675428477,126832664776050024732057585977101518399369463453949442483774449437287762578890372587561086,126832664776050024732057585977503301986212305973597332397574774716312993184091490712920191,1030352308396678145750697615606499044743925856981456301608959391920911259497217692785467906043464422367360,126832664850160583218461742323329137189012777012241898067379410558784547468889608832524417,126832664776050024732286757045919859761424328234430539538600143158434620906766188645818498,126832664790873224056382108161585221407651447049021678299139888363302828762794490935222403,591099238718853466915920557246345553602382464080352872649635280695297364495315904841719267017876512242927796148609156,895967623865973225473573287077397302118467373289395838720372208210047369838726318364041215505186213175429,109371047835201809750192051645190100356258224278490701141650769076137778298065251805549464812316106886,895967623866030263477014282804741837453329708988055044174358613064323798934894390791283717307423527116935,15353445833871386619033109773318894848769920711743679071970448099419457833622259291068508057739400,15353445833871933009485864098747197639255376346919243629745784178356128871322704293793814806634633,895967623865973225473937693122876285092028531342553353515375003793057945812196509703366559308034705825930,8808065092665079303205301882297595324229070683457736597403234392279831983306371120559448293399624437010112651,125775428271074399183126646861365366378787358315576667813106550379960943817551822867169308644613398668,109371047835201809750192051644858762611718942915414243526231297815158777793112228169756701442353242253,135618089923703613646796059503105494547521874411054105602334329424450455463551049867588554455662043279,135618089923703613646759004223310456084045095831773475022736939491708020698439538996294465154080415888,8511596055689562289316114545530931431068215086383460289205196043655443077049658881252756950196369,1021393329427987301754968827260492047158038908773323866445985765700114994862947160592558603135235542589586,4991224191936219435190031770926453306409504119294772647661113948984645226380409338715841586041628505560686739,8441100779662375485268631861551453043888354399638797242306102894634514737431951375408164619674574360609398932,135618089923703613646796059503105575461918275035740945983771714298093007560923031769108066293231231125,1034831797881041902315717852932463693293847798279162680696642296562024519479069883401803605202436112883862,125775428271078875213708205030090201908312176047338017219254798889163453560711937605782122803646013591,135891462873202791980113059572739371634659341091286136974083062490171499074511014028350687792001556632,38483200975584932443735373813973375817996438772818292117662634893636182131537508153233698212258133778496974069913,8825953877871919383940332777459189875197370781199041360721512012371141579211141764888248576523498491528454298,7339766774710519918403701004736447847730399118920198579606180473882722604012126924549064162102752550188064923,1075147203240254600321609776440478787960348160839820333868261295422982435993666588768298390055060460642460,124681802908685379958576311150686944999751353191785344093970174398458348396100958205308156207815565469,131243588474137588948081533509767882520395468994849144918297576342860286575351018508191519871552561310,2020866521188689999126888763820375039857622026328346631402333710761488351223521162868021108895,6214687360863538104474434884291983454449836407301915578046281835520245,348295136550352509404691742079052194041,306407824741526967164695410258377089279,124681802908685379958576308437582889530913566821992767609944991467563617455749955635557955390832484665,229281494487936062202665891393972627686501866936835269441513704458103220057775403622834525,38944762048520955777494148786430302,1878274002845275973088097565631718568584019238771731093857803879306681660240087593435183292768,5709649635920062280498360201058381828137951586,68035645843140247036259,34401264526974473574346326309708133,8459249431308242196115653754450473697322339529631016720547171840272573877437682562203315466440710566854107639,1032623221595244408705524139947567590005168402224509111456936097856671233737590832830809875820003608076793,15387285077501005064033331572228187173681980404622988439749765366768856581250975497928379319034367]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 135876922678616251476538924448930121236908349575244019025435918008775994984464071500682941426268179607041337336496428381829777681459554147816009738192016038149676602881573113314107396153224160272658637197493671861852420678857959928915971269847407634274690870229851700364551929043287259252016715290549910707054438886039638634800602985954563983777421268371043061332457131902327267606097543272912797331679090962620643960511503481838922401490036049124485815418604660648949624923805234841568912652497915945851718642894504408015610192220837513359274416450725781782691135825198941703041592372767427086517342849207153899888428216543782622520943297530618186479526521572243363670905656024169539840322262480421655983071870719193305004535973896530261590462743552863575824525629031725281636229048961219681229496761471249937117971951801522078361386519544309489587410698911310651935805822700691598956368752506575575473724991061927012145136958216788391774183674851677925330576635998244169035605188120193430324074014631652566321773136507541483278799464907764619832525599935130592535946211338789699093689524181123140060642894428413593247723057280282627790602036483130914955857922033798458474162437691964520041602474692146484959886751490148570549447260903426598217602614512973512903252365213444262094496995238999282414126898289028332492358377570917533690460272734365604855615087624123453131056303528596504236576622322041800940327166988463882850075686476365061939199123220351823773820806404316032865873512906209565377420141430190573855630631628600907137336853494058779780206933081305063509488655147302002562026140072265230891725124853423386419508216869076352792850644789607581467854932722720076521731244504335073500393358485086603032248267753681534726939776877183142266499587793981077287598840609099559975196666828366610191353797574675174923183729474858767126352014331026048066945812371617756734240050700100913012276660822516366808849989885335630150642584419384053437413445491424203084359394696983995149221652495681258661550963029548803086748921607827612911481062858813771300718942774580530927100519259898375986329244610243679986834283964317969860840745787275851819878533666570248347786147820739493443271759810431941176368311933114145089502689168640006275860692144853418089981708821615346638662125641339284992888411122911338525315338523314626043010604607716967835777550845934336736518409745091478615950115690287854628497231256074073633181708615782551420180198354742897907929828980572043323538516309344038818879865885268984626435616653807498480222088000078704633231467403293358990681047591074645029089097363321286534454102766854327835491442857740714334822558250428344585486442831069936350517451772901593400934955634372177180375120176378864192850519759475900973110813577369745858974020848385738709269216419269594964987935887928245147278436946692110292543203311198835758921482777706673967521577752411864847367103928196908115093951546989652031310703333450580780699981894093564038779663735371996134320445392673262714475418717970499059489315162392360038047645577998132346860707245917571386390640117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36997413005813602061590875504648704,2510060994916229661596928086083300108313095,36997254528934768401858196700045832,40242826342711010330506043954995721,1878330697937134407230631295438011129599851123611204643524141279984474347856392253998943543864,229281494487940585552331161072765199171276850891135116357511372666629316395320714489930298,850787727663728834305396496170673736600545007598740870634285376061,27988463682609161413661849389611130703944435165934353914018758660890777756486639035261,1878330697937134407230631295438011129599851118861056702365957673799153538240174863704066728859,36348603698803543262541502466761628,329669233399491015512468726807767983005,567690619627742167618186736078506416362622663206247960191804262491454554191189071419787263313932522633876984805041151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 35625346901884378365584602758217162311944905270240398297920221863345982053240227275422780733995107488113291213329879995018406689290786186770951444397453770027646891639424704472513445006171327964640831034654023633415273353161640701542123314774538401360642997925732801879406534151992245671010067901175716291088063392409630452468636649684068045620542460106329993281025920379995303187105323383009655626183789993119198741746449466104106091947733663666715702562454725719378838849592344642748815150093465333416690513517295328642087761735878291955781827696594656705450753407875346237966645745808411824760624932129243936613035527599703568799832354947441834380251088331489141014865082767024423880623925797035099437923259969173586184619634310681814771196294542521835303788443825855512898702713714842585504597053394058639269156418055623631832837587064414114149766937399574123168980376634000213714259337368449368425231191134055012394593851806612744811103392795165016917585091919665023440047883223992777410587996781245963148729005869365406667965847995680737922203131403403857528588059404320926650874315818319478354227296560387071704661067990712187219323741517086627550842141161759353993971525128258314817279273904342094777037404990644152274199174893067411034451106499077018158368734462905476355452682787142168215147524269742169147579348047055091480493084003925658924544484606516667480156000276240392423638133040665727233944661111950038701708025818611065361042208766174559027317107503635533219190420956496735389232833688183989059592855321114939514232312209173963769928923294351692393465253066186403974578703165125383443292731541601213778421783143320707100551159961189575046916592804624799323432144817787754114460046930034323625626716950652815818366468388803220603106319903521466371114439489726252882365522357714462443507043773023309127003118243329578860160187044605645197823655277466467428880903622712355588258383170110729698372128071388158355885392042625566894851394939441046358367454485468843932376284466253932372580785608289180116100456873110986347451018917766362930503723682961281750730092415255288149193916106261773738562821626973651473358771130801541027356752750194341829045442070045819681101706136712265237008217506851495002887188342885144215444251775333566737191990032681220038561587477830452612646108788830828023262525878134977780224748927312212015155225368149391392737594536218543318648487077857099038928404085488222233192591556584619504191950004407930454509111687866770054722407126463636765633925290362835528299222538304431259937712099523621065300921793802011217758138601168528828355067026326496479821920974967590232718653869542117163548392576918480769401689258978954851635445860613814417166912413703863344263757250805564938973022053120118545952134538906813250486255313415844925281485661037214821701363572818143032210668495781273679233164353584974946954)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [229288415275529102445145421806397842968731826032843835738031942602435734612390463813035075,329669233399483760924227053562556228677,23728934877907250036687133182407866278515844168,107878785860725721356684802164015007404298054191409409411884105,1481004569150229626816968326747570483340371,1595520254550901872460393870129360730479366339158975583,5120677323338031513768032314468,30505942508893287263437985714709635,1229689590450466052846632312880172625478452776017485254921433826544587612589225953194629597341520199001285,4650520324677770210999981682947155733144794144728504562884848561719276100704521030902887751578825128075623691271993926954,27988463682609934732816484186384280857929235459684525533458724046820980407609159230791,213346448285699800662161996189672777143,23908908860643646385541535818902004913338099134,1021393329427950632620657133542066453413716953622850833373452593759337391980621021137003434844969060378047,1878274002845172221564238982299424971260462198934227544736336591906151091581123651418307274197,343619555180926900069804938295100515798,38944752108732571758101295780603355,15219946644126633295724647025977735699354354374407161029131881657508879977077480613362073092597212,126048834611672275673532381126630436791386836369491351038981575008534718565844216392275907318596609504,15386820631307650839054245742996879491136211041613106918071683333294508535517814729207625541592546,40242826342711010006213884897699299,126052906353267723598321351617406580520817108493959783716961775140944736068617456564748488422031730162,1032592053138819282317577266189356538195040963538873147708048460718578206874539398884802924974407380215283,68035934126307986908660,38944752108731538506212998047081973,567690469321016871733365042122051377664344549774264817128161128926781894792152047394273058925183819386854648670430719]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 841524451810636496425423888106422101326502500755809420299248823040836363193639805599668697901071261004253293369262417773634493752769142543036063050709905742294007032549777509594396873971038043938595559424429909972660346249776222295001743226077591364634985541826695006416141471528673946194233811842088515113182769191471934773667534150660045688358493038613057844663498065708648370180116586060684028746279250137052904047233844636191912113207739764737079594828550999672419067279938304853255625561816424447494899741464122921058474091455821728332535439145128463245828148812209845570769570783442778753767769243031097718740557063149268523714787870267793806075813860049166417093513457754862724944391934560030044947935507114775340643647412436890073736621517405605165511873543723161993439090116621257405921359285559710280179520990505876027817070846724205249364437259286341734657292910840336875417775650977419104849807206204975069379796436105874824933880938139323990311472643534103288726558422545465376507606110788407349667650728889016671941137036786483041057141445448284331246759139890378632540064633079921829235123434149296049643522793048000167039385020362543576675982017327775348681074787052360388716132439439966018530707089162157552305426707779564797219567748669602723578235619227119589286319950925690309310699786523146318907979378336953149453292584928496601474855036296940316981792353993358607650143937031032831070128280332836715322472592669319971164903665202826074057904696154753886336506319559384894267867788731859987527552352183043304470474260581387747680955379736673472872419234835439747729579581504055109105617560256768001551852485335086663693901066134067476957615780698726143158088398306132589291606650755564180810992137218523781282593281679912701640946100860595492604499301259694679282697758514258149843542569245368415268745932569344600944137383230773685122252188939661974025514710369060316818432457153483619038306095355886983318630868472283649179630540632353290748750497538390766643589444796922689670982963653412074015226224202370171666779708595681655780417023469274869912039209168513125042403540580156844240338241767561314269285041450558347831092905754155079892881331558558706759397504333963450651761262815192616229529577775101432475231272458565926107113299968178593701888582137535375586170221402588699612235630013512181722602203354433129766423396387214900453034106108749053475506765850577314214886496437381385166571492023618668350853707519877747164253540620080371090230584973828102805369031884215030461523767245677398948669629903075040582673581727174952752149809634756482308887595083656006869187164900846508394197848453965353585251957981482806321041445909152923310831365214887240737728340019286475149882004525020088126369185993889970934653140985390603551546859454487853721342618308728473903091399041529449626992515056059509830639156269029923621688)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660715593781087295934627337664347536928016151858161199218766104396390598430881464224358379287742922123803032966257550853,124681802908685379958576310246723855922430471294690452276897119267667910112829042567200105126894347823,1878274002845172221564238982299423766007838261915662465584922281896302311464576993311477311130,26773998929515800940641452321515191,1595543630771462623844256757371095052337394431509505825,1878274002845172221564238982299423766007838261915662465584922281896302312940406591200788850575,102284437392,1878274002845172221564238982299423766007838261915662465584922281896302311464342786339107874780,2069001871613459173593639282693170227161053,1878274002845172221564238982299423766007865202140986415283888381993090082472084619615021410271,1878274002845172221564239157550599250047935695050323707584975935826372772458770511824467109874,92604047179142575905236487202542750540148382561771903086864375,1878350091175222706812621019941275924122090635574046704139921287541325520195934950542039689215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 714403448989161182497770603502349960659833786904151872919346912651168496617769248518074119079812953271312132906520470137576630556632494344577234441192101443150017799315080316305453857746382694056103219995525591662621564631925380358132729649087367151158453007399441479815922261772597101041079309501243260121510509556185937707223387347269510826770179415829570517862437091356246590123194755587256951981243234030191205771600990791325047207511992227187259673982101658522283571501570807656698918176320574702343015529653826229717630307319622253304457381779866622466464275068457120305876335843455750702949243291230992367277424078197859217985962385071772929394813490646444382406725378147987315261636357375759968949199139331229783229831932587689521773049272798918131997338135901902683830228993585416967606738881204549369467011932857548186654114719369216162478045690873327462828951051165993619688482025965527887697969379407412092306302052695271519180532157649944292949147328942799855255038593916071503422416221199136485915722981609113622032843597213796936522205402403237968754292689467023933561902460570985723018131689331630836213085261614962429301797796163428923825238276594141197915007935427330806715884507399272508648612698803569908408769535709452157043235062991875255480136746821567905082037862582912475927126227972621355324154114193716868147864138440114268154494799577616562476112011866789959792735904015754308763478988727929818027811867669051385016691071542461217072117058084096221913217823860268096386153986725542787089500281667212940697887450704272178695312842008006697089965854357787086151364143359955576860945993456748807833203186087775189502457265839547576734072025566036364580118365163775325738068420781743304634316689092224761590174248237080649902778547386628880778615197394119638498620471046543368413202233423920794201136318183372359825124109548604361783392265082625978631807164173563244570791125409976567181238001707420527333966881141223444652580498902454608623401137236021456651947419465926542658112716710182343625961000372624286466334728046539765542754819898042684977976332913858285366516865446813776685254064162557490303623330934843587520051796432574076720644353446653386183186866767584518550431291478977249392886819096235871456302378204745839162563973948010738123288291394719182883463969329539040257807673376619597108517869904836227744841612655896718206057593378772409120972854913785047999051103195286941590449134318036627542135486824130071514710789934672704861534711588809863241789934312586953424564068716761956806094629278320774302590988833905808514454258552838261772967678583258607351199239171207575290863177441918757285488717279908865139914584186689064715851747738915295592474598647455258561310813356863444412674716980334237494311715311548582603157847220743484544375428860464491478160955940177268)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40242836263157024138059985339197521,25962722369331634455210688206874706,245256683492843125474923215834355017811,5538277075787185123512037665683469942421281443846979161962772991515400710898198175059840206073830000719103171712998549588,10142324025361441522943000325826646,2439314167963033696482458480210975667955799,13470951455340473889361958803792467935336376411,895967623865973225473573287077397302118467373289395856681131472398678806495383493926206084572412582668381,1021393329427950632620657140951855538904786927954647225609829072907178190285518645172088690486175502280798,1021393329427950632620657140951855538904786927954647225609098322088512738826416802755730548976347536009311,3169280052597579674625787308129,3179183572912727533298298300514,138253991913213185178547718289151764581,573444380992426457156742638886046262294836952475189263908959467563042718563544226686445685492657667811430,59744954184086025799771058075968341849382713399361956879089402732510357608,6147588620525511257272678777496977763730274755653835459988892931532908,18056804426208970589512275409364301898127487980750696488707699606677096133486518250878009848801390,8511596051213531707768802212633223913964837663837775043674745606001734882640877566163155834480751,69726994888208894274077611262277870790230973623940517607594335640429109352158384953853007724051277936,1039013190391792271645585653541815548437592480801845751422622133924592274350340503774806780019,1075202158048254703960793183192840455823557961481775241591248816067414964013060789484667006607232782674036,8511596051213531707768802102137870980116039216952718624740511388646363587707281817300965787805813,1025872818912322540810966839773101756995239499522706951775965690638553426327281710496344229311834088384630,8511596055689562289326970826973400504933770978302124772989020591156106747822020430115124820420727,72151907442229238266654279355236877581415897033775279845384964055099150409892369312906729320710134768257170778232,449627134000705284590130283132740071833611040944684767512123297132266365823099,126832664776050026057475975523846318615325670550249686788228052193269381000300611489605765,16815703892950562350283254057313397214787250311,8511596051213531707768802212633197585289318757943979210839588903765719182921201306216794943498377,30506011848044368562120718799251596,44866740315001141342709766756214926,8511596055689562289316114656039752819718687604720997503033333094787241616586211986012057479784592,1229731421754174495422517609677066396360908594904938770119066510345407943152403568400897265939285443094678,2786688623718897750590084598212096556398641615077896242883316568201657161835718813,30505982130228099601593102870292641,29856945022911246256150563133106338,3990271235088644383247680403806659678780594258991580547101365219993771,20988882395506568637877373998447627524995890027435937391640012647362166054225594254439488816327669278090288507157617273459432303118887088,2357306247030429951114795395261,29856945022911246148009197032614079,42270324398794924303762783808039108,2941563158437869562961677035718,206935575538622630881405532871283147245137176348372225309029839465073898783153795438765054699026966397668715082198781681116534385697659922633,120974352219143707451026935364485294283,70000534789110081849263741901041670024473350569184619837817254610248435852190755087590441555046017231,1211771632513043619162172774635625071253479612039608058642233913736877277619784665631582577395347342076112,74707121772288536017183161438839073725645756729483946239703192997583680793144682518195985792808854674549011228885,34401264578959464535507890432223449,18824324472458768444223765541562586,2285681695678317316783732485023333843815777721558243333757892013593410316094198373441103898844,126832664776050026057475975523042653433766944578704835873637995652432776304801575570876638,2285681198112106494098386009208069497519037732735811321418389738746821632685469250810954557666,3763604910482614933174003083491,135891462873202792283669917085093146978898587632911952431289871060514203163650461251711393175089293552,131243588474137588948081532606136131222170870554123836718494327062120189566211096804498706648835139825,2991094064390740015298436868340,3733735970368301969457898137852,63215655485977535625849138250885489342331608410389,496667670253364985566040994280097981300002335622084062010771586613996164655411,766329989535098797594815535810925010195867116732950910,76337109779142162402440993379345275229807341523779196975982976,573444380992369419153666004732780995245376021158512628041989892972747293721776436618480775165894140733877,74124259670155416719313383487843028711583532243414902806522345,131243588474137588948081527177498430296214680788909858349474048024397217916687398785237494826384075242,39665940691315470876770245561314425463168290382587581681035710492723136267362708790939898311079574795316308918324248881244671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 239733212288043853633724438956314602857445190015412952238030588705719035786834820638940631123748834490683009881690604258204448875690106979672812848960686048851794179478384583752365019469371378744118877964042794484383457312086063166264710676042149664726645045341157323184195498795960548490404611020289473006756805241473479659023774975881315734173159869482758141373351068389675681163761446977532412634440997844534833678140060442545397459133234398927222822326860792247266961988808741771563097247471967907049645479096919438819678133130569743970424321310659891497005118873546090955833918111340048671914495093698134973118738458927897058394330384168437950368168293975040320572497352947718206674702691640052191464510894719232833269032589645180585669305930382760521844247169950169291717274633100500625521870412250221726873605772642653603373385749973501677366380485695233562523591712868509233339670678372427509772784927824958977383144335278409728675467780235706239515647041112939057207936509454495246888799088693405010419046939477055644904248788166208504887600474101360135523713656662273924953663739827937670068986307516316583713159380141121463195855882452811684960215188732333783385340463482131249943049115908045901452249445551590363195354336760589978627122696133039199908170439631153539689620412484260589933200576923675675872794694298923473470998177190215363840168403459224541006729598308484105123895841954062803506756218638743787946746037564973276120358605612530072577426150441584861117149014900859957856284648921885067609611969656435327631439436703510034246538836658936222923634995751954718526025629365469195471841024995719134278483692046665348180156946213111876590566905087897681039076683268818975815859684380197631441805910966625902924886968452218480474816555305888844155505404462640352244700131022301083583870984365911065109717267592518350514698410372511211696536336009419128060999588355442822798372597543814369953497494436164169046690656270408986557862721754462850799244300113100033456107148877274424676367465767363427239460067901395545816219866542206696879683927741328738697654512559482495635448317530984474836972689985681555224499941915108009291066161158010211882925022005011769530972244999701419974593730467031520357107139619618662412855132962259976263415133220338865925480389651155026508937662130834524556838561537066822035582360512706073654912005677117732902703218269579064729903506178410892417509188688944153430486491853913353322554618186768135782369156227758396187254848838232773089120224014398958481645412407656684227403115313021228337791289899088993049621592461593113758176366276282494640201002523002721650170495661248981461687367696070333501180866216920516665652708760581532314306938785202025745677695674681055280343613382372060236037178636813191902371487979793392128802652737691385903383926608559611187126564291345365966516694670724508314278128512641043323942792728521563078177097890373891924188811762158089890093054690329469989734898348718888429404869484211457007372743770388099614520734568047964662830895247452032192092105756283763466013648853013817755430301329365307537525193223274319213742418326832291504)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6470808500509495558794249689710388323565260934545258095634452553607700,16021451082874836458549196943156224015493071556156860235790980552905145455886918484633051526703642,16020945858659373650888858297940081984181273103616128041559304968452541014278369759237582434183751,1607519175187752042356017750890372275400455142766651978,17201286002215812768202940979915343,7716754820065617141827287383943127901741296236,315254382391991765485287937750773078888868669559543652462160918086053890566124562946956287756451886792202259773106876,34400957528726243840259128787348201,8825956118710787603135595547716845195395626042125328816888624815748747344827735089485858524204929038199925561,353589089083546430226425327349546462067,131243555083038891640821503197942048636579184878087073491303679190411348706439428013183954606872439668,45039895485183296709899062777656166979381213214704142877893252087049792764893895575435260798161731298940204988369161980849020,249912226732972118534761324590168419197,42588272134209570683554629408496547083131346939403654312078219,16020941782596671019784269369151604804403368167716997548336105343825459273948876704364779666516876,69726994851541250596471192656339038146738428442291651335464518789353709806642401635435934239995046797,9318614553301164793296816965124058506607927759888647564179,3990277819115619795162574147260476185113732333892551789275890403355540,135618089923703613646796059503105494568914237125251913645486699778742182609627877222321984075611614101,573444380992389790509168573655143053987054487497171629643195724122569758021439244163799051391149373762455,573444380992389790509168573665093936615438200517872195445168543727267914565662099821472655250557614795673,70000534789110081849263741901041670024473350569160672402649555224669764517649991532897180089762032538,573444380992389790509168655189961765303820188449331393846709964146608725981281582167419052030891663666076,131516994814735465742184936608315764092594721377006297236242359267432685522726448329919632506913663903,651402747754950807923940697075060907314235111246570090291002632035364620375997455689439026160259082713149850490350499,2783106833409340887774589135781,573444380992389790509168573665093936628926401374234121372712826116690516655005585712218773415008386788263,70000534789110081849263741902477287184499122138226690956033350558040942458150279231125236180678978473,573444380992426459643480371144087989023825605184595824364279738006387834732283259118709322289864350215082,15482503027134377760552602568456129617994078628507355860127290342032384331343407262637,2297891166231496493352251141040,45600675622578395655092,230707273251118795605193334606462723210519927041911091304583075000480301493176,3666789717468756094434123576187937580101057346265563941957337402682297,16714488301824730090027308998470587,134831242885678234715287371766528706132179909979073,170161873905298689369823096459868449730,70000534789107595111487011556741564555388559583974615969772661869992397686163722747824066791003499470,6277865072220193401461350736663112689459860052504638434260,297767842154855974751142071091638741973,551666569950498290076294279320612537661039882204719194347682476981702038953771523378339910573096950836538775758285816,11630833820199720919629924894698441893156002788393456836300593732683831958964068431401157592976269568933620121068036886792147252069641215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3812721098415834496762444720278795667529292701335692255824342897017304997483449632837409678073153164993540481842108941806554608531189697479397828281397961527304454333961108941993129237352275977205049027927114793211094702456544161782313803149660962044583229285165193865605837560691225247616954150008383992458398200648511743576453199959150219487014736233003457553576804301807669105586017531717582895000114983878490999352462698310992698988076899625911792837657113078234924966902386479910897853555832990390425274256017280238579432368382316410530657707072158845048659724065403850230232736217246248080566126152979597294296447082600043273722368387562222382350515665540854370681500545380310079227430611736178309068295631461834380091302188944617633490298344873453848817000133566654831467372073234379318123218298799286554846725022060705242819649422921306708418913652408661823707834883214329335651626063528321227157938754609401667613292099254054725347143945558439232070627386149182535656057551459710138322099022234481379613688191967105635991277886732034908708495652422770450998655075592151278000991712524317579261398928388600412127222049535825272302489834995151666916688841696303236476880684865979150143553149505491637928590288965545770736738491216539966162129006917716706176539526164672619869301952340423729074980665340055688656156018431043129193949350882241070552493327248173918753205267997406440606508103278707441842068061505233575388423539654027774387272547529883013930148157390417313890351155273273807661515832339816362736957075759769673139421101808372375098725916560878207423964988157765865893666255786370716358554324308473744000158372833230207307347356324506253871699997840051353750845877524646150605098220304954887550980038392420921147723978188043174047043042005953289293646828657801383200370149356222193904562102365583190313838516418016014565322462233703554019061381597809257226303016891607988634240265385468909304327202625173070280804570541520569296138745088179730182421346449102851410721032542385220643619331470572798727233824706201621781672555124712390759969696692993444029206218461401282379855043701609604131735796471713904264933603620678489647256544087521058794884378907823064708777524192642280569263549998727766900861375719159228905498704628952235088338765802448259707576708264454768567764708299750705038058377912984344149486384980767178839782118498864398148454323146373463081547718015139218826079776648529047153208217329385647480884616413636350189997716221273488455239147540991904369541026982565836038976637295082579937555130641663153746910453720385514604870396438308026809251966695097519989372707506219336320115342960587291360112785702395328201282772036131808973286178032816597817061733001598588529702765401226855599027274819925759031131507413521409400161736736670641612158166326988902245227756466307205799008460791723130700786776138826336642217540974230247506647780570596331065150231947805152)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5709606073129982281463646862395991272282238113,2613538739826554207912102168471311239031994,551672732544592443083859821677230609171341671268192396463704709524454752452705506904292032100545273136043792531565823,250574081738822964200127396881602030896,170161873905298689369787067662849420593,140912772155917445544584041270301306196,163707095463903733683164066085658798683865382038871,1825311565026723475763062940623944453591716082534052904052105860460852824800663381679290101098,271180037053621070811828468729099595227,8511596051213531566952049884807011492521780815709430094661196141278529029130857071204031564721637,690834965676575801227070175399305496424224852673243024749079834232470395546507135437146987130819828416984080122490351,124681802908685379958576311151349553088963248041338772291895990038613935762224740946391725274732539376,4679299417081505889429453443187091086985383222492067963247792128648773291899685596532831451587270023693053425,340171951865479320583145954773057785816577864006117680945802700736817432473074,140908309877202263239162749585537904115,19105975209787085625079459891592960556741762203133619585527365704083418618,4679299414620781976662038520822854379598085822513738774038264995417544112832060753131554312909177036002668028,217631442134553488545558014,16020941782596671019782459676045505544253792475251861614046269043444084421231020649213105700711935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29204707384181290904068008237937929403953564876504978536281221435968637754158646235371398147390292796816869759378509280910523683326214182678255167428977778777554408633417551358445181476132750183705383398596032192566977724010979418372661644073673743744523896328226843432164771557421706859049280258858667133579964104601136201770391528522692049691544145273572203549480106474100612287888429573848828199006926484146554648958573729697815947874302439275925823922498427690483147900052137105107577096968634105416619320865582801312778754813993044622731149869987771199545974912916292745706889148988954904142160845336954219773696716555426735467539968765166144553705600107653777529246603648789832009494670411853005324318499370465292665183466684111415533441851191227806508737806184619554131745105822580942139402244603028412920263627339014710375023812538819476509419864675036642003951872936673621619924551464402103262470005134704756126066349638576573044270093517572850932287415223398922870601168886705031696571473856450443208694169917697895660165309834877930495665649231488371120027747974983048629234081254428876451055421158231988891053522036883298740943297478733652923016536346425845023006788314074866674376834226192985083275571295099312007706339350503750604541991573320720647767815562011746977233404796938746284645808475272078775653426686783501994688642348456074099435232759570756758481878248635485663248495587967988035542617378482183845987879502515145538199330142125141822996330793756033369698626474059637627359404069636906433331218332874045958944404180443942573167401431096580097662965096911713194348043597756892114543455025474248645237503459534925117832711236137808222686171275680481188240946007288952870164068608951528249872986208091126920267112767053479123248322633276059272082867667717800370765922453857867416284089274940167319371096026458043244621451409899129551655206355638666338807281877656650947919035905725842699704419306534722166429713474646050324087075712413631673203657123528317466394811858666074571643168974297517483665437012664356064406561349906038180018125335236231102858022161440284669617574238602006994656523397731719215801230955295181768439554124272985875095765782735163901925098472285252127645758710823997832962117969129926706026254899889931602006227422941221737231483178272294233574317654099423981075996686611425497206432262649303190087249059248816702125270748682848640669969088014632339159982341639692371152375818525112611199937901140752593510812617502665897396557347506757513104967968396885324072846702340826282331289624932772783699346455558615568614619741775005708820585513916586188154276954204862106634558317831115153563401963316782704041371345264959280022737832269085967352739924286804501526043628198781684823006303530225253532972168394027962733933514489986772443459376695374049778139628200178161768214842803824368493009835748736102570274031643403364299192819058739412)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1955681369945882692844538332439366620284436474251181423628575231408716829153787112450009705984,571203541823825924885502749123883591259510567991573872970885130888303712918015534015611416962982408728078,544800682545012729416719558466768421257010741902650897,3179183572912907672899575459350,131516961423632292222240380611092119878730372827530381019227057530898782500703897753673848323810897436,1039013189906125048587828223576458086648556758300760276539977531368629666691863112418399268384,13618563405897344801246465174344191673332075238651736507768438085939771704889155929054641388269089,10304702155318300434201795156258342,26043871829302538359198280382492200,46408252841306608229047321319541738675790741581362,47371563053654512610867,2941594590952405942802891419194,3179279078495198955583523270205,3065329346290153855677305642511698228637158151642429894225,571203541823825934833242405659520111463670922857883772327178720299442972406109476603855817098261010951764,374185711217059796835608598939416287567328162147839584,1039013189845401819795223071650493849819679390782447762476237033560321074053241965359904435813,26044713632156326664020482336894573,29938936276057447385418354583809653,213350911039757357404988684168257973885,213350911039757357404988684168257973887,10005052861550576072360632763586792032583479489544934534785,232140322929540870206140056,69726994851541250596374847305161571198673335053231399864528551625459176653675382234815948758223793881,571203541823825924885502749123883591259510567991573872970520023213139939606835836207394600387733532815118,54886124755945468893416989948925315930857132682954004744254985678955654938,571203542291101620430006744747429216162697075799002124048166055312338518003142306457982835949571187781413,766335836255271984840568189924797828217555644217601830,8544987156874335700921421813050810021770320361774925373936700675921610561724529250249317801897775,39665940691315471133657773960752333024526604886948622589553975232645069806726169186729234606007584323206537628813958588772145,573444380992426459643480371133230161576660317285857586116689620377008519019898521324553136587465157619507,1955681369945882692843765336848526077140243781594606396777900707203833745859608909736944185151,297767842768925011777625821053514592212,126832664872390854879452681764795208239828282443024688926970400573026827213674401360883694,30506011848043778176200983613026287,184602864468277054467440529796967769142495316655914122521565186803067497818733974873972533844772030232362063576571447994142587429635026431995,314022468287962158538582746241743196946866720475895045000858862612883591431586510066954637537104158987891762264125439]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 91626286189899860405394768468240459229651970991528920348890758345774313060685569106206068505022814402391572080796530864412362897563484068288094875273985404553598832566374610161184076046920054081349859454363258412328523777544964460248758291265871438335926020027014233665771411581481111030508018201032098316366832534865753770366857011862017266219126075755674041803695115549791297769121715075794143220775413726104554020616221138672705743430494642893272871929401150591069723362628664896504545575042095034651825273563163997435876500324858993119122541048090699656289576230254960051593840591020806370119912885337923080449101442306488861078446506622128789860565624603736251672370185534643583612782868416873479903505484337161445703232253574141196495301908654266879905521550191230723533077784447851225654592063375119506546683911021436035699552339771334085239887217111116065970981646026003498739739978425564391758601930856241703459894610650223386935505261034332495728562036164611140195001343449324836366328259103855292891562308404554137170773664394523549795244175098282451649259788586840826210160111661517501135212447916613905738468156281744444450432930833448987183649266726141369438665288011046676538164606708955962562391726865114915493718559936487500831348464660602927410461758360102942915997180133575727921890764354385332671730347512035872406984092360230051910238911423286402074587390837291111073957496068547711466211144809480125188594165688528939808609326422211459367627954111055543434417483364056907609462572867410333634914128021909653459879240338134988614750074955262916649704156527375388143318488055859420879122385415438048796258100889732449599577892129013995847181674531576425835731099983542250100127648562903413635243421957236164090479441066307210137834065027824527607446222646711238717432813894094710519512467290714455040799221857708365561817429911995766898010723118704525985005014901817754524383891747957263594496928101400094791536822910277818764163912448621548861923517185740231173340310379298058330218769926043596135209211500145115387466733310840290314679969987582094474569819609608654792353723771225293422087215610034152572205804020963967905290715561181865208802876205681257575742017475799923992515706438808454172739162970898436555465678009262791246051092990723129255570554492511800321961994577843501778341421481970784485363120908632830350840067819459673024789292442029929232463823131150579577944911581388864020612181497600628986713026073181417140443867544875729790266866770726576342635224394660614248641004376674548193581193939883601268295424224398145836423276866797330231486849212038699751001113829056749507971680922719983994324238207048183112286342549053609632454530256544413380991576768283039467702067670856903015661024650471996375572878667052883342624570077204436260003521442337977261509694911849925915873487923723654045951560070589389129329591762062327519015849988109049034868498939252347083955652)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8511596058176360618822965590664986393355113398804892961557711986764343286866298300565682856767600,4679299418448737849360051517190974845706251201304352341740177846672313394726404625159162508332669164425687237,38483200975584932310215812713960250468079567398457663550883956318090195030882366698117151906481420102567681175787,250569781907624042811965614090527256813,951961242420438702093376430261471545139029982450133125893969932377895615152992692415898430267649819783411,56520008011287971333524876434132551683864669998834577521625935798724900779027907903158207563348528898073396621559,169496123933986714469429140853066510585,1039013190695334286054530402483435530488908255605833465401479033539431157437917451417574027545,30505942510100884899528681235132703,124681802908685379958576311152232976621352440206130421042267449296527677710662550425452528375378850082,25962742190887637160160638316097829,169496124042937527775160660264784179495,44867215732343591187166017248211240,39025881766491910105069208336806186,8511596058176178471368666258894297680758115127970030254407672041260894307894222575644404674048371,8511596051213531707762467402960858782763657522308936053867030702748752439959288535361008716329333,1039013189845401802605015744324415638801188442073268320777762217551245044712954537646516973968,22828553210027565741728061383027051826078563339056127163798284887450562847730949009905,82526759442496078066707218672088830805140401241204557489839219126267683567581070523604011099603407743212901741043,1039013189845401802605015744324415638801188442073268320777762217551245041761403428258950787578,8511596058176178471358714382373991882372716605841001969434866498344922098316900603463094201594364,4697656369089957573695679010999321934690868225060233078977913735466864354973997115681567060953039890183991807]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1092647008701848975443969898608310522633445479054144943899855475027232314523277812247160119379118001374153517658228559131990881553752137561952317536887118898959070154087538193610368668532852910910055789376562653302904470945507737402327523480270400471514373247701482735203587839287281529894385322769532111733055149472881831279248548798943844103875311328178175271954233742498144652434691511727364872104657356966800518813523469646484605075684237407605796797655395724537620765063104414359400288153113268458141832692911970128581744349776993301698877070230458937335164723123520406400385304178342140520133887300451451507937857781409473553398155467423410742441661954898788316960789692072361008493689601058001632572285187541437728614253830808428926855803196770839964007810267510386886561515702237925574455270290854630605974528995378145893617645029138290420684228835429864905318013485345129925506786637589326271389054293374076273700811806369823900600553545470303958504786544143630462888145326430809373376334298846955487785365052954797522631154264452577682314061984218165705609504755611717688246957085322385798019076814430597700098874226636002707766301731136377757391567074234085284911137992236972438750198401638317323874654856037774586514855236571360055085532254621370813350052428725831456221641085921217829372755635305794401485903764507032383613247734672490394225529469533737346120312574954932997167279538035371970735789800689614264957852869972179275070735337917002949509891346529063956047050753765707305582041447693909971596430761328552747328115048123450031164844041359075195249389136813222461068492578559864325531541699554861094052513074401136008425914238601151365885767971296708932268871912768012187269444178897055783472737986588480891452614276673333496224121956815770103962225364504555152788846617606392136256555992442178807130990301496767786381683956258599483328802800088864426094445049732499649010543127613887014437534607216458803289487730367861597553968863650994217353453481342256300549346699408247969093039060502144469378509258946577173959213868018196202011555703589845845915504002319879903822522353935790806519136570257776075503892079579875607529848595239500921490344556140113677052172905339369285403022905873369130870663656866919498108597718601577788924462594052590209792694600619566100070997971540562636885083864796590974089635521308258469622979149622729280842102226105641165975439500339353158003889880209829226099199622316353975259784847097197957425139297163614064176606659206459945101029572234646330208210705522195330860803143433475403827712762795809189875470134058041171224148694432125278337125235159951131576885691257529851222902977711880393108376155252921481030712924935543843958384040240574695917954415489589734987121129161753394163991776417879260170420554600296995069157571821045611957438679377458951110168874298445707875048641376473170088538130751437)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [140912285378089370295122160470866702875,1414231470423851024620008762921121198550232191418996257713273396688435822319965776638385975874409324502433948954561724593974922031974,209896795789246841378648837960754986365533915086149673610630711828225561506670,15482503024420169034674998288220400191581419257971701703200025600511980084884517532543,1104521098978861947449668380842029057175752682901156741,1104537906381506617713100182263364248012994331827319689,18418567331989838239479334831403916,562748233813063229696312922045334324779269998371402946187408806364911999341797886544182199910442352187840173235614608,7798466497908233847548938805831353441887379759471970793788796759692594959209853708628206978524304802637263775,1955681369945882692842439918458981140513162463692604013018870616726705806248543863066050278304,131243555083031928993917084772316391774377835629556588078298344483976890373491569428844964400039310246,140914881526516225318308131789267153832,8807605888943698430512925631819526572254518963217662921531512729332614797529555660297378729894251730546308015,131243555083031928993917073916034962785277303648984564189694238840164619671945757795973105005472363455,140912934415194274757947432848311661505,140912285378086957904493866536270246851,134831287645091554907806795720798074186260248212425,16714607144068501486533702535623627,8511596051213531604012755446325547682239669571153783873428887977316244736893123632767262701761501,14767376979867085314798589668504546,4679299414620782058156409678273177588562675390403037854564526926339211857854701443432360388679642445116453863,131243555083031928993954146382503607447480444004020766626083665928559429815469380124391546139684484080,18912295178138945610346442130898176887502582769,381798440367264506104689801977662623834995684069671820728912622583,636634962072946132326062416666142576638681589059301367457833031991677827669144581607060854292414064179558987400852479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12105546528662379374488314206521134937240449219555965410543974865592968276134069977365504153940680695838061691417413184583480625275016186015768178081892501364750773381338750696369164977393332785327577374659625130196326374365083308994483726499532111895390041571161195459164229722549636022069811792317083417431781337481956207498000948782038374447082409601264404305638050705934755698608396934844397162973604162209208023474552323094722913605518939260716149639432940436026823265145718538056862154770935415862417175012595062003971972559582668662592831753286520980069845916316516839673909253603516711986477605433562734616032506663586596331654906717506935279679019925873284682239498672161863999371700893980318174613930818299414243209131746353970018036105115886393244288300606987834551430790228898709705687783836104846891150782655394173520164410799998129150686525113761475976294572104438994737220041871186586188076063627839597704272350001738952159160639591127906597506046850616365214145707771692992342723004366800040130097785385370421450423078818006677438370958209538290569039460690601851382290099975865215395641533289417300530812197450030340722051173357356632472598772399642448038171328467220472641397587695473371704934434014330802414940136710366393998237676371920898576931243420710341593298972403658396437378048663276793113386696347522197891612149634027256470578297868878893076058669305583731830005594793547467711447595135870805651683359155892865408089845252931694696783485540923544800275692741915591404321138917231524362108271051311423527405867542253133627816379777667766826545490089746333246567298404977108544829585203034178995486817096418023635111076802692983731432522696393828614495513441431256017042546461975401714615706173734155540750902410646013736047890714409649961009161462637830674410122264330339418127764943817561209523932099239274125807011509009915374944501451933265784300078660209551344266224012181867658433900678940631700438166659790427866253267256207911740115532271981061331342606079432473376243427118496170023582716695854583502454664009084111699624060253925212285085743538900069370312598861580326717751737845142261361131831889214771209536524995786845332562808860987160060486206775433174336330020429168767300685487929476798184787240112917355079125902103582072462014586597349609326093525458047718119559224478144422466884712722437607051620935071281148306253037035326768327146651381630054245611492350078839324110128184087305700411164272698499233602306084612093052044253048958680422628489837432162817857671422913424003519811474601860234814225049031150396559505121948402183639646214570220144008721557135639373657630392678982652081015304729036994999464489032121884873810391219211720575673759069324149333758943972468668041114011803309749517782153477710658864536569315914821883694354344814069532054983165472617016882208822140180)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [115392651764484719374157548767393597399993856347050418926540454399266173348880757171532825,16020941782596671019769793259582959893491265137209566238535600426108841504023838954643007918421091,69726994851541251810698535847109213363456377203433709375029295542143685474201250215994907149153186983,36159857919100686625074118327769125834865023971332300353352991,8511596051213531566940288977573016072544132268134526891283764067310359314117288930981843034027358,591068425766721761630372150517639867308213002357026263636515962200063824388542925469835977560064441307945288389998079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2833343115314099909602915897084591882680757156927302905882980401344273630132320129773623072408533603275929959125241844425733478658220043179382540532215969048141760694097124427374181445372002447692501507001675640829386328825411031707281468939798195838067880686349743266834612934499889551482337872431923960512436919272387997539605605226092072577005096895751277906503019136626941700321751915184914984511862309485813857889988625985696787649838359711827258217634446027075331031631221878460829186562135603288969034423538790045117698204388974072480891299170134526176400801535357693655025153514052487696317183980271621001426200177089351665903784092860760674474674245613954752996549065537525348333141959595247355339634100612154435936617727090819210816947140283902902264359084965679199842060130652990545362200442635454137587054023574787247342873509258449933453566624326387436204573110953409411911386601489029509377697552114090656794670506333446193689482695536790478085530676164942789028698516672775300857904813581251429951502231295057622859526096960895547955528827589570473253817430389350116089793586523626726877972044665326919765868448378839074466122760300006454896980701926411809396844610311880960739428352208190689577462155730224696189464016278901455702781040840650836157691126941740805613910042953781964416128994605639970945268626575755246934904316938646757633666503573245247071944203555345133308568944737610944607313068050491596850079334344320633740037449746452392325958367092893497663533214303715522701396477150486487192334601672087219403626499905100522758424768935945172999266124519616946875512474331935901844410954410890928001570840406627380013285635387091270879035383673469261286441183791389787060886348397997896341089033807128346135202906283744421966058629605319454437068101725505786401069040818342410813966403408470411906375091493188851179532767778716373416330572584215060849375819190810952258546264673194884812105856056719505313471288037133101431302410859221845576475940155441198264150665553685710019362147988639708372644261965163316782375452129987148267381712310887126189266451322829694400790154729145891115965083634103197620137598305968331160113226675394303534405144053580496097623273634763777264601085925364704522738214009700280400243413738360746150796737285170736426638874332538485968211335452697925121246018936384093217220723114108587845086606653842715514990361700336607083462048623805530585081410769648422598656010308756320661297689731185989731263391379155279336910674896929751234638358317378446067392665901646568748379621087349331992127373351274135625181585582618070634785695084051578217335050344417630189278193035004969023075255093683268730968657619012831100442960848476763817789993174692237573436883689285358796543613718510873636694563661022423971612)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2613538072778578030124211006786074184398467,1075147203240197562318472367165469552277162959377156109370817837592089625949027804608680440350869588915859,72151907442226777542802633464910422714408299498995123893481523137020096602253495727581899115403871323609970620113,15482503024420169034674998288220400191581419257971700648286940403708508611643401418746,895967623865973225473573383420034050354208096807441959230233039251089298672476866818984159589157358909435,14604761167851160664366336044447743]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 227105701253390637689658177365714227934070301221608780562580762067262658743159755185013705114296080912727159993876793993824837359532814554018078932703814099449287034320320722920778284213168619954653612628896230650816916556470229462651657241197531704984156603568342515071257157564972786287648497288865713570475684085943628952702420670246794673467543019788879837198658043692981358289816936790620775671572164033764473430978148146262655302868962390423435421966637355321258530550962242274938274748687946591561926557931201155107043479820108683167727246195337947225314366150544956324077382310036082875327557464572158809710255756437092499716329202523018637010996296469974650516731733422073854433600805702929959729862913098114953059667991914260130735560047609785918361151740608224179039718010384821932553591339898982257626272242050454774005292529000758596415579481255762414843636950237502398232067184524844827052840507024623238305308361044275250987385443733573608777646788100915559444362954078775902361234136529582795754080276097604091569791712331910301791583295190576532338999099587976696955355716731695875112934742147015985811001543319337738552850396062831326935785799129863559424375135253341082862079299456991534881667631498121740620496393634944155343387681473288309461830468648750587650044199297438165798197735464736636857035014045270648812711219543959398058018705759977023399288637309880348684727461607476048944945161925579816451625937727287934849424505897060307439082093881772807050678528198785528092186386255151834183712418566197825182402208796354940861705137458551798988918180935535867202542335922087206807383397372180674239332470406436131818325454878284304205321550195491729098497172441009380782615319147766708905296749138747764763307644043589413735957086258974145320979286853507168342961717928543056029319997210154602267418153114027106239461413183586889381912812142304890191296965726786686066462508460851337548070475258668174876808796272794478411343205957349227879608992103627299398739018587282377933326398208483253165451241383303389807637629552135843738874264301989871127663383457536895181606000907479115546093340019279959334795088518140193116591263179989733707369423096753215954774283252219002584523737162995012347841167226084469608760281939268206466629659983849221675342848673428464563201824874380523757700090617267769086671473030163248576534420290801229246788289523998002771371290395859986667591278094378594818791010694641441595554375416262183050424142452638347640103420022775577690197844723029105378585830476819644507673430103544376991280152200146101752473042000537949378669138395161163776892502129100386090903983520195409330828884035149590150755500681767215099584116802204034787811606921048960346660064704288790875264922982599231488477908258117375071670669)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1889953982473165165365600376980029320261403718014123614292839404749573805131807017]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 298 s20 14336 (Replay.Compact.unpack 298 14336 9171273281927152542288253970272429493663839196840391877138808591364578584901643866883488873367911322964021123734037954429918163368529821420825770784284837377582586160906106191476055813157721717878578801095942032044181885785824605169566008806700152143403572330423132828525626465353894500554943501335894217488025007873608200324082720177706078016564343767413795677200342797540241311859570375603638066671285896262095869715716429648577525627883831885838403102654274036212955366795030576921344574791970998147428736955161901594711050384334318775173530396544753809241042370643026024151948956139440488410671960240103091484525445015755316167397675657793224871328415422830563312809728618502529109849574136187826723638741754602775916839335851347108742640507717053019070111738227088119156148016875754185483133072022514096922111047755929560326339915645611106254026529883257500940848692413717847828469706194392539362524876654451343979274784277525991704163525343763005728134063558822880408795776756354536511361112080799742438764450964885004882685625456295825828111183632626667965657252839215400409390991102027005105986249002451059283918384707691594481077762784233548229037491106608829483109057207506538795542196199650847428431898568577703468822429832738244211406943969196140770946756621637529818814548380401951802447313372060106121858870254384651951853363981487400060293772174064819346138812020083051371508223945270517532423027218799634664943742059085542784150843857265614278158222328438758751072935919313838292815863666261825118185113102387011981142095919972954939218439154822790795691941265589554647248855484181162663416045816948160733141)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923698704156116718735521815271559950998129830288951147505255710728 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14633
  rw [show get s21 14633 = 61514547676923698704156116718735521815271559950998129830288951147505255710728 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923698704156116718735521815271559950998129830288951147505255710728)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = false)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923698704156116718735521815271559950998129830288951147505255710728 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923698704156116718735521815271559950998129830288951147505255710728 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=180 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b90,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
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
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b100 : total t p u 100 = true := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b86 b90 b100 b112 b113 b125 b127
