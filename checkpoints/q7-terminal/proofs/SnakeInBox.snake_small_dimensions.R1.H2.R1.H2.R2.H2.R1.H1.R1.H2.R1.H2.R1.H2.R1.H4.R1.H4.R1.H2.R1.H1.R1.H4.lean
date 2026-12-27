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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 8246941245443)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 22541129293829) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 4342025) (.fork (leaf 14844413698051) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4292879) (leaf 18143082831881)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 44532435656717))) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4309265) (leaf 4342033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 84114854322197)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 85218258296859))) (.fork (leaf 85214231748619) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870927) (leaf 35736342749209))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4276519) (.fork (leaf 4358439) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823216607263) (leaf 787387293610796814962434359326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 70922862583869) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 802244386511778662864833232900))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4260177)))) (.fork (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 48934106603603))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 66528440164439) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 52232909840411))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725718556701)))) (.fork (.fork (leaf 69825364451407) (.fork (leaf 53332287299617) (leaf 4366867))) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 66528037642343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 70926621089897)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68727060930605))) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 62129856897071))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087)))) (.fork (.fork (leaf 4292975) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 66528440377431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 940910596906454227163330347068))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023743041)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 91818415939715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 114909770817679))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 134704470073493) (.fork (leaf 100615985504407) (leaf 100615582834823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 101715631349897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 4424089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 88521357615247) (leaf 122606218076303)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4489631) (leaf 123705863954585))) (.fork (leaf 123708011454623) (.fork (leaf 123705863938201) (leaf 123708011454621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 106115691389111) (leaf 4407735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405495)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 141304358510783) (leaf 141300197744801))) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 114912724066501) (leaf 119311307448517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 114912455614661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4587983)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4538835))) (.fork (leaf 4587987) (.fork (leaf 134705007206597) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140204310257879)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 122610245066907) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699612367) (leaf 140202699579599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358772959) (leaf 141302345474209)) (.fork (leaf 123709622460577) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (.fork (leaf 133606166782051) (leaf 127008828317795))) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278518376))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 134706483601589))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 1242966761957119472988094644342) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985919)))) (.fork (.fork (leaf 141304358953199) (leaf 140204578824415)) (.fork (leaf 140204310388959) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 100615045177361))) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 100617461096501))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13690830859) (leaf 13691347020))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362435670)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) :=
  ⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) :=
  ⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 16107331696) (.fork (leaf 11275624488) (leaf 12215148598))))) :=
  ⟨⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16107044899) (leaf 16107462768))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 131952670539816) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 105565330604086)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) :=
  ⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 131954281152576) (.fork (leaf 13690830915) (leaf 13691805772))))) :=
  ⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446))))) :=
  ⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2629643))) (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3022987))))) :=
  ⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 19932512272) (.fork (leaf 21543125008) (leaf 22885302288))) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))))) :=
  ⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30133059600)))) (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236563))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 2433059) (leaf 2629667))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629795) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121315) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3596451))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 61 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 21543321640) (.fork (leaf 24764547112) (leaf 25301418024))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 29462167592)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 30670127144) (leaf 30938562600))) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 32280739880))))) :=
  ⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 11 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354481704) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 19932823606) (leaf 20335476790)))) (.fork (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938677302) (leaf 31475548214)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 19932905536)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112))))) :=
  ⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 41 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 29462364224) (leaf 30670323776)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3481795) (leaf 3678275))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 19933003852))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335657036) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25301712972)))) (.fork (.fork (leaf 25570148428) (.fork (leaf 26107019340) (leaf 26912325708))) (.fork (leaf 27449196620) (.fork (leaf 28522938444) (leaf 28925591628))))) :=
  ⟨⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 1 1 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31073075276)))) (.fork (.fork (leaf 31475728460) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 41 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28523003988) (leaf 29462528084)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092))) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 33354842196))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨(endpointC h 41 0 38 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 29462544470))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 11 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20872822896) (leaf 21543911536))) (.fork (leaf 22886088816) (.fork (leaf 25302007920) (leaf 25570443376))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (.fork (leaf 28523233392) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 32281329776))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (.fork (leaf 46843117578) (leaf 67116753595)))) (.fork (.fork (leaf 46977351692) (.fork (leaf 69667201725) (leaf 47111585806))) (.fork (leaf 8799247) (.fork (leaf 72217649855) (leaf 9094195))))) :=
  ⟨⟨⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩⟩⟩,⟨⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),(missingC h 6 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 77184312003) (leaf 9700477)))) (.fork (.fork (leaf 9716863) (leaf 9995425)) (.fork (leaf 10011811) (.fork (leaf 10290373) (leaf 10306759))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10585321) (leaf 10601707)) (.fork (leaf 48051224604) (.fork (leaf 10896655) (leaf 89265382093)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 91815830223) (leaf 11502937))) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩,⟨(missingC h 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))⟩⟩⟩,⟨⟨(missingC h 14 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106715816667)))) (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14796523) (leaf 49930502200)) (.fork (leaf 123763548905) (.fork (leaf 50064736314) (leaf 15402805)))) (.fork (.fork (leaf 126313997035) (.fork (leaf 50198970428) (leaf 128730211053))) (.fork (leaf 128864445165) (.fork (leaf 16009087) (leaf 16025473))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(missingC h 27 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide)),⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16304035) (leaf 16320421)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 136247321331)))) (.fork (.fork (leaf 16910317) (leaf 16926703)) (.fork (leaf 17205265) (.fork (leaf 17221651) (leaf 17500213))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17516599) (leaf 51138609226)) (.fork (leaf 17811547) (.fork (leaf 145912177403) (leaf 51272843340)))) (.fork (.fork (leaf 148462625533) (.fork (leaf 18417829) (leaf 18712777))) (.fork (leaf 19007725) (.fork (leaf 19302673) (leaf 19597621))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(missingC h 36 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide)),(missingC h 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52078248024) (leaf 19892569)) (.fork (leaf 163094143753) (.fork (leaf 20187517) (leaf 20203903)))) (.fork (.fork (leaf 20482465) (leaf 20498851)) (.fork (leaf 20777413) (.fork (leaf 20793799) (leaf 21072361))))) :=
  ⟨⟨⟨(missingC h 43 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21088747) (leaf 21367309)) (.fork (leaf 21383695) (.fork (leaf 21662257) (leaf 21678643)))) (.fork (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 180141875991))) (.fork (leaf 22268539) (.fork (leaf 22284925) (leaf 53286355050))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 50 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 184974304027) (leaf 185108538139)) (.fork (leaf 22874821) (.fork (leaf 22891207) (leaf 23169769)))) (.fork (.fork (leaf 23186155) (.fork (leaf 23464717) (leaf 23481103))) (.fork (leaf 23759665) (.fork (leaf 23776051) (leaf 24054613))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 24660895)))) (.fork (.fork (leaf 24955843) (.fork (leaf 25250791) (leaf 25545739))) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(missingC h 58 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))⟩⟩,⟨(missingC h 63 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 8246941245443)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 4342025) (.fork (leaf 14844413698051) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4292879) (leaf 18143082831881)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 44532435656717))) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 84114854322197)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 85218258296859))) (.fork (leaf 85214231748619) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870927) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4276519) (.fork (leaf 4358439) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823216607263) (leaf 787387293610796814962434359326)))))) (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 70922862583869) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 802244386511778662864833232900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4260177)))) (.fork (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 48934106603603))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 66528440164439) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725718556701)))) (.fork (.fork (leaf 69825364451407) (.fork (leaf 53332287299617) (leaf 4366867))) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 70926621089897)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68727060930605))) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087)))) (.fork (.fork (leaf 4292975) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 940910596906454227163330347068))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023743041)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 114909770817679))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064831194602836918288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 134704470073493) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 101715631349897))))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 88521357615247) (leaf 122606218076303)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4489631) (leaf 123705863954585))) (.fork (leaf 123708011454623) (.fork (leaf 123705863938201) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 106115691389111) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405495)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 141304358510783) (leaf 141300197744801))) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 114912724066501) (leaf 119311307448517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4587983)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4538835))) (.fork (leaf 4587987) (.fork (leaf 134705007206597) (leaf 1158785629363652716748094996564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140204310257879)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 122610245066907) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699612367) (leaf 140202699579599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772959) (leaf 141302345474209)) (.fork (leaf 123709622460577) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (.fork (leaf 133606166782051) (leaf 127008828317795))) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278518376))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 131407411962059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 1242966761957119472988094644342) (leaf 4407799)))) (.fork (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985919)))) (.fork (.fork (leaf 141304358953199) (leaf 140204578824415)) (.fork (leaf 140204310388959) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 100615045177361))) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 100617461096501)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362435670)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 16107331696) (.fork (leaf 11275624488) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 131952670539816) (.fork (leaf 100067235512366) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 105565330604086)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 131954281152576) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2629643))) (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3022987)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 19932512272) (.fork (leaf 21543125008) (leaf 22885302288))) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))))) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30133059600)))) (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 2433059) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121315) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3596451)))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 21543321640) (.fork (leaf 24764547112) (leaf 25301418024))))) (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 29462167592)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 30670127144) (leaf 30938562600))) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 32280739880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302))))) (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 19932823606) (leaf 20335476790)))) (.fork (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846)))))) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 31475548214)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 19932905536)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 29462364224) (leaf 30670323776)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3481795) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 19933003852)))))) (.fork (.fork (.fork (.fork (leaf 20335657036) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25301712972)))) (.fork (.fork (leaf 25570148428) (.fork (leaf 26107019340) (leaf 26912325708))) (.fork (leaf 27449196620) (.fork (leaf 28522938444) (leaf 28925591628))))) (.fork (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31073075276)))) (.fork (.fork (leaf 31475728460) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28523003988) (leaf 29462528084)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092))) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 33354842196)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 29462544470))))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20872822896) (leaf 21543911536))) (.fork (leaf 22886088816) (.fork (leaf 25302007920) (leaf 25570443376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (.fork (leaf 28523233392) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 32281329776))))) (.fork (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (.fork (leaf 46843117578) (leaf 67116753595)))) (.fork (.fork (leaf 46977351692) (.fork (leaf 69667201725) (leaf 47111585806))) (.fork (leaf 8799247) (.fork (leaf 72217649855) (leaf 9094195)))))) (.fork (.fork (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 77184312003) (leaf 9700477)))) (.fork (.fork (leaf 9716863) (leaf 9995425)) (.fork (leaf 10011811) (.fork (leaf 10290373) (leaf 10306759))))) (.fork (.fork (.fork (leaf 10585321) (leaf 10601707)) (.fork (leaf 48051224604) (.fork (leaf 10896655) (leaf 89265382093)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 91815830223) (leaf 11502937))) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106715816667)))) (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575))))) (.fork (.fork (.fork (leaf 14796523) (leaf 49930502200)) (.fork (leaf 123763548905) (.fork (leaf 50064736314) (leaf 15402805)))) (.fork (.fork (leaf 126313997035) (.fork (leaf 50198970428) (leaf 128730211053))) (.fork (leaf 128864445165) (.fork (leaf 16009087) (leaf 16025473)))))) (.fork (.fork (.fork (.fork (leaf 16304035) (leaf 16320421)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 136247321331)))) (.fork (.fork (leaf 16910317) (leaf 16926703)) (.fork (leaf 17205265) (.fork (leaf 17221651) (leaf 17500213))))) (.fork (.fork (.fork (leaf 17516599) (leaf 51138609226)) (.fork (leaf 17811547) (.fork (leaf 145912177403) (leaf 51272843340)))) (.fork (.fork (leaf 148462625533) (.fork (leaf 18417829) (leaf 18712777))) (.fork (leaf 19007725) (.fork (leaf 19302673) (leaf 19597621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52078248024) (leaf 19892569)) (.fork (leaf 163094143753) (.fork (leaf 20187517) (leaf 20203903)))) (.fork (.fork (leaf 20482465) (leaf 20498851)) (.fork (leaf 20777413) (.fork (leaf 20793799) (leaf 21072361))))) (.fork (.fork (.fork (leaf 21088747) (leaf 21367309)) (.fork (leaf 21383695) (.fork (leaf 21662257) (leaf 21678643)))) (.fork (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 180141875991))) (.fork (leaf 22268539) (.fork (leaf 22284925) (leaf 53286355050)))))) (.fork (.fork (.fork (.fork (leaf 184974304027) (leaf 185108538139)) (.fork (leaf 22874821) (.fork (leaf 22891207) (leaf 23169769)))) (.fork (.fork (leaf 23186155) (.fork (leaf 23464717) (leaf 23481103))) (.fork (leaf 23759665) (.fork (leaf 23776051) (leaf 24054613))))) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 24660895)))) (.fork (.fork (leaf 24955843) (.fork (leaf 25250791) (leaf 25545739))) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348549,290172304045878823540396038,29856974738307892275596510602104840,329669314667782341886561420658827857929,15254194488523662509600632586506252,249914984625692740376979467474434691085,2436488464164506157716462047249,149555675439302476629079998582422769688,25828090138671026999321,128285431239459014621594155162642550815,20690494333762205640413192758431783,2535586541190792238241093783604,3644649027684030516660369002549,305741587804228498985678562294759821366,43974660955555465882030788471492663,837276962872,311057201673539447808402394296527491129,2228539930171862519384753442880,2795589178279578608743152335584827031729545696354209435716,252573765135816230549585931142220648517,2069084283749178021665724448001423702396999,42512821916204311943080085215842376,180786690887057399296261342489443831889,4536095224758256227553485590620,29856974738307891843248747082846304,2177945403340812686520137377560824216293482,265862476152207873676006382408867254379,36348613619248819020206102291976451,43567269502090665129625028923592965,3437806266905655774725275363075288754243787189149367929128356897263878,252573765581478272060221599536183152909,20771485298711682736296312020930833,17525824332698954829484502415053076,196739373710084838569004015051107209493,4753999269073820604872522731798,3169205089899514502266808701207,34400878286054996355003299541553434,139864740123,271180767299607057586199107654264819997,140940972319,145237709088,110339658018,3644650234838908657026756776227,297766625527204496884829708158133866789,281815159004971260743622292214492959015,3644650234838908665822849798440,252573765135816230549585931148931764521,319035490701483669729178003869753413930,271179793743935201530920368754601496875,42269670743487100654289191162679597,29856974738307892383682901658997038,149531234607,129667010864,149533528369,212692057483959033993285391561339703602,212692057414605377573633345066795798835,129667797301,146312696118,281811264772426257750606996552715342136,3644632100508856551023087980859,307072357253233727294579514814862135613,11419370043260716514491187004447441428989088066,3723878398533872701730916634950,126832664916853205244809332433152433573610647564532642348236062138819544933713741158289768,15482503022608267261918144133468148043348334047587706035774450093403970102041231233401,187405197771446109934424449,35537218121318102752085457021636994,212692057929625910616795628322530791813,169495393281920125410579043881830453642,162180745131974368052331511499049046417,996467079515227683972526184061653845971349,149555675439298849851621154694898651542,28485105850021821747607,736386377052811196546500753731421801249957694139273631,19959772940111325255201796774367652,163509973147561488850522944444506804652,329669314667782341886561352488838500781,1393966070626449693830307833102731885056436,212692057483959033993285395959386706373,20528096407647412101169656234512857,15482503043418081994316944351935081349130851952656486830848792090258627111961993155036,3169281252668872079474821173725,28162508938491131812286360107765039750368255646206620616068733229723324897,1687921509493019135519189357513169085174244,25962752021863400093072131648688615,124962117692699872602535172650304311785,19554580369218378997851973474095597,25962752021863400093065534578921966,25962752094399687139706233443357167,162180501663809199872569316104876757492,212692057335377215059369014069516308982,24795072468312591208952,157528447146727162497168186788067840506,3624840776063483376198047175163,2505862677488504301101629575678,927971340988284036204731806112934920081280989680931327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 45014174913638144085128234890746989493126512211873280623197004766765584784296537028163067867504410326897566625295961153874289745146283987896058756162874527951441390122760626404325122516328893406516647078683455895264973950129911933373688207962913152026727147761992476269399505269350149068229754431347002554309451041912283566060489391189680251191750824719576842361830604827734737743688291482390625168924610539737695211020379173937371182800979619955522519269668753900688892297806135714514383353252717492091438271336934025243379012995695175391338048700156494595206243702556202655916278177760545168741609648004967520373014738653081949907568894025166682935780309680232568436883204176428484540823532063680976167802636796732985276407945104557462342891625004264599064397051293699050695095762721538821398199095517755945324999125207367862521557749245768293791606435488250998622775303964950194301422294335035917119013470982929818882120677071735840718728244942888418379813080263426484564117183779909890402045128733285069003727441206019310483842829592244965160958516580576168747059238032467125315099811762268772656387395368225227232375390569444303492963256240786910605902684309260621981334763759315125874587838389595288857401958697161148072812672626229519519895214292387537248741072989421489409227563031831646741621374897517253907146625241007042892449657425917232293488387619352572198821043987771541309445590732832940047493924756549572717031855932210751008446808603578622076854569188596646993497732284972626746087686893511777084110088394943510938821693730649655092746244627472430275158513135210401408056018653490251855625846374984483549450485998836018701889558201766141630039545270847438757357323081473827391220507540175153719364678712595101562548969310418956156450678022612742423397479877765398852739876487126077218404111927186476946272424546903661033548276719373538761114627749086469029910576150819609250999329830765928317202312485664587595885995748082370247287050545061784297709502385577224279795183044147515445206395078194844992512420301042621792109122951982762329691628892148737250174058239370646398189224866431035440017299721283408502769663229393707520768398097022162839603020182850824770763573279380629918101264000361743116392026032618069464333755667463242723777238406273822653027177155405581877382542491424453045833318574380640495490266120904641255242459095969039876396942688888295896966482940761502640756707443192204833259674248139785884160977147533366154001057706034674165151580497171453182187579684350279111745852401764613350817142826671129632162757697311560766964068801611389443501199488151946360175941671824323401187845657930401534622351872209575084733000164067594519024733048231725635232334555466812183160631733994393671892724978870267971420510782132611141186053349372146923699170691876846706049075689151951944499990811487421560616944119479350729242652270329009997605003900893024218687869019871811345512983933115400969790461510756651353536800282287269431900129695626668740317729690059403419254729400381003484618636082814364019834939559989975089624599734417898421210816575191537925499013272575382082895006935464690554711268073929887362974221232854525385353708982937120500358045581367132820784923274935323660976652918)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [6277865074778133471778691914691071778287936474389873988110,1644360053834124851057981014944967000494607,35537218124943994551041024373494295,196739374185455023761037313553412002329,265862232723678546680097515606527971866,265862232723678548598829126245079847451,18256159438275757776452968318800424,24015571433298488652639064568369746,196735561181581219780415100482062914280,419654085315631804053460647255549701372876313559947829419200385856,28272990842722461588398444839068145657261987030199411528547889998489621314,25962722379003041012121119165551429,1455991589966555668760318743368,281815159004983351034998308820271502153,2177964678688214697677821434983189379027786,30831758551861236223853474155991883,1388501611495547285938273101231625453933390,1039013191120278263128260875056861164248323372980127943396363094776906573430652403262371435442,164836198801978249236536777690477925300,34401264525765547754731697400452033,1039013191120278263128260875056861164248323372980127943396363094895753653938579223477744341975,15482310322857667141112224331311046868885238930690892323494640907286360382669075551218,16555529316326492187277286658235337832006711216851080596426367731616061671543087535577322354119679]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11117513709652340104330780039021526999648025041947235532634948343880612618666081694592068589308428976884803419933740352177157441223332035559909562693060265475452124884443867777256556520739543826944528440612620761588208372091874734681482831030982659860155056655620311656314953394377966899619540119894851559601683458828966031130392203679141769656018228090024111434133966057911293408096487388422927994269333711280678623048363694985356911363608642964561404956812604871163816765020330936988851478397905007408665282172288655964084346568039536321962590649738505034022626500764984749972968488443191487043573525136893027937040501653070200546623901057168930214972035817214469654859832182846777858486935054632767463128362085027365602704048599374906203863649774588345134126010709121919641179248361233902452611069237590980714706990250102222346794225817686693692028076062676038736963165547966239549702659195603593185980987150271601196469935426000241005344191491835092295629525786845679154653592328493677059889842679378584260676480256879745862130509454425420765719767288519679532960867960179786846161662356645745905298417547007975266102379777975389291954150142234499337995489913086739459267988205468889523514764840784411081622990521546263021653936080954670108833104678857639089369139178818091762303010659748539222911806402674938208743949101822766395786940364301421921729491940393363490849359718175117306000850054467639586442704352566611880044153457015497695090563937387761933095645988468117128947482176356077379895278821209657944195274714542757191680206014981544286809601343684699181366943112768319894872614985141741405575451350497969185712135397673525821764703108343684540475023354890421456831492746976731679894413321335790847228782412955276667173446486187257469259401237975094858832903295040842451165734004435182035387970005159298702232969600574495372951260206844978579555472586234076546205650559723114799186323126560425235115687458135145028117508628027224419728074896868496277648487700837485880883732626327470656314013436381644543470553466060572838302067868003685914566176788281997317418399253755060640473338001711370682414618607260414832268614034629582737588366652861922636544445309237624043865015126541970782750047004936542382349451468744136424354536603331365105660887240556519015229029791658718405123640622272907004756258875702871111696663703022767451245235325619417799104510666999130846478110266541966143919331673831891541213906615369046020916857308129198168945910851235646419249915476961959833380375061503680433660317812857007011825609243435986088567303710260968694917877675284991102691189113448033411995455087106132006225399762894495878187585534528237973545553869987850509294399939629322963921667707280001965486906032972382563525034265990912296047235376790504988780055038319902615949362669965520022593659196094557343092282285222577701806671157)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [209004190203027195483829063202642501465242642108880671530757198933,28272990842722461588398444839068145657261987030199411528547889998489621591,7716858267898354063674516890480368153685922912,230707273224119351806249862002811205635016750253724636089048888079520700306536,43162096766047774152942870219265129,149554458405559515556282361740085957743,2436499344496882689379034404259,43242750948432238402841872903017958,3437806266905655738804487317842412078902374956812331618205438135670247,419654085315631804053282143291310068225387567970255324483941733877,1303829857519002769804472305067689390758000408302032784180943962728304540890901919835534661119]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 327391363525218411488622804668870858976028997997617885635194252417535211526885343981500344528862690691207416458931656366372164755971812640054945790838037088045974962785332227591691285935460817033562207724532680117533768670549712185261788876703387112840421065237801242239622577748003919848244745093733751111203230396246859820899724887138010405673227075957514591503208639792023446805084322191680358466884748799090514609529173885820687714981957247908330453617093847657128834076147010326305965395082733866108531520957038040216425063651023610664161813960686532552348794232339816157803365438907123397043381131326047003556545452322973315948447426737686621211733146589238541129404256842900406199137568174034551483648608067900921990695458284072564936514284360552683255254224319929173549243773348922189829844845740924319160793198125283361640042307837549226315074961898760135355584712206287208268552379237681961935772945196889608645762967991356904841527322391524459549143584725799645185110243629436305123463418907342698537434348494767476503860749844591253594263419839968214564197262886898296058494552886745714639855637011906050565279412364770987460678589479105840096943105503362404522314383984120613312421876477065565730472173886307397867916177867677115151103433879703423414551602109850291564801798158690539354415908986086713083903476523365688904136693438324067072444917705911322022972139728905341086729329411035015091718756968864549060438964307894379862240465559923249369722816368422685565864049743558227740428777232075468156647625013072802207246382131986699099866316302721119304054030878091808771134427868274560102785086785940416973452049125843987754555074931064847382447765666839573418227226541334911379367355289813990385793938176563960315672287229933652875551958397458471656221834030403977471117552800813030527408370307926284538462503618024721467341290112352949002318664079633589782329604337339244359498872775322599795030078004098954072579700931488994613524274748107655854689707659722794965372761310967485870375106194064676098549485819855080166885763179200712735455500675215729081767995330846701153227640292262970466973309949389116813932326302923479642970827555618382761991909177700430379307727235740512628766012542791957050995312182132602609596586442174150289063683163463877236409141346347288563174197108879599126750951274045377927088208156299022280424267952068783270953831157379905525621801169944258964305357855020488529761167066744898894413573651489925269051182492623596798121932365129207389221714893976932339031188109215462796286995417234506868644002386229576586574257230007077619185114128683936772962666111056020816704211741264047783218120068126538504894179928968992363396160021978660251066098999750820206508555805283044076977394067536135863602598327426792674828049752157319473461254726273006313218206236782900966766994131226798474877)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [563780949669,271180037251692689122488069898568996600,271179793743935201531046476141237638905,30830530399284353119650688324736762,252567355894381476621443718037472712444,3208861485626584720714412201725,3149471794041146863022618121982,4199373111202938668743448073983,201928716485395986418018180937821255656180377120222609978146111199289402293633962073593600,9517280827589491479321509607861220936564003730551052137977069175379713,231768110669998564799129516127817744720755877700153186020160557553100263733716216742057732,231768110669998564799129512836808630078343793390214820905459547587628532466556490044839685,3723878398533908730527130326792,38944762048520955705412363075196681,265862476172014914599720371986606069516,297767842154862020708585894520412968719,38944762048520955705410162441328401,4679299418722177576979073678425717786940037684049950160280588790785048036036437744112758179941972525178066707,312389269503778111859021455581239777045,265862475835286759219624245176182511384,329669314667782341886507307093751011099,265862232723678548598829143839681812253,32454242362093741088905258800256800,2911758290802637286683556648737,2341300877963929563555027474510490168104738,4575694797429831507103958144805,38944454997077333360948870497736488,25962752089563983969351706162403115,271180767438245461506337321580575332141,69726994912656807556436563706781005971580967323534036867191332672318267383456639470883155389843937071,148459853616,25962682735907564155164629111150386,36348465030176330186136438178846516,297767761025218769955777781656116533047,297767761025218770251015761027040024378,2221506200552036980309000792616955120719675,8511596050218460135313207510634668596165674727324424220086852500526729552853607717280500000659261,305741587853746100557093773290724792126,2504627776457083889428273678758212391049026,311059148824479106845913790120268011331,244597424051106590845695162835050862405,36348603640774365979220955191318343,34887794776707811614253449079101257,244597423605431251003163465779297949515,25962752089563983807211123655055181,4536095224758220198756466628430,41657524977320113908159717963498964063937754142547,42594189297145527381072347183257429,34401314102605517420796239815284568,4575714140242945341170752362329,249914984625687903935524994637622908763,4912455596463820795857493038940,38944762012252738377101318684677981,329669314529129430118844100839923423071,212692057454238801643915383324452231009,33816470359286348626443273781141008592770786093451097376202099939683611492777614284642,329669314529127012267078770800868202339,69726994912656807556436563706781235164043755954716176373327368087556836179264949953219227168871454566,44542568424457712653901311507502952,113278777098418822272698911679437475072252835993452,40242836246231324181125711494944622,212692057454248473050364196373801211760,41945152189828673927506035142104945,10544766670265815057580245487241964792448763014180277589875,30830530399281991810323858977593206,30830976061325863755319075577108345,999813279286761791826310117152228161210990778504025983,3268289863133308068728265840512,1137509385371621685994188157317080332076561649256306562,4912454387537965143628763895685,4199313873395037688543783950216,33330803136229916358713408304435128866110184383688062495889146837248885421476312160139,30830530399284353119650679734310797,3941850149484205748954369038222,24502874109260193320881697697503120,24502874146735860711267074377717649,69726994863763466454485521677795974531564601394316315903566838837712826224831018199047390973735933845,1644360053834124834132871930343378427254678,297767842768886324675532517439380133784,200734117808355358642840545602935658394,1481023850745307100354381416260042962179995,1101580559825538042718301262144090851154053824177018782,40242836263157024156072184019195809,32663010704527322219755909481178700955821471959924569467847882737676792470753133369250,265862475865002157194043504385235359654,380176407275923842260080016913644009504578146004178856,25962752089563983933327306921514922,69726994843383657549648873963511859129307018614200264560380677703328572486094585796651741788208830382,1644360053834124834132871930343372253206447,30506011845625926320801136804272048,33087969524701700454019541773296345716649498455967224988121716702307177783141772728242,281815158995077412869076046160164296627,32453915510862602248077773164025781,25962752096817538833002882751961016,4199373112531194322840518399931,6779657420543939,2115496342394820,18701063500433561541,297997408198,2445592787654599,2603941789538248,2608340372920265,346857445322,347394381771,3008611461076940,24646540691069376461,3171359046342606,3334106631542735,3576019054073808,455856723921,484851292114,4134648807725011,33907071830413580244,4297396392990677,4460143978321878,4464542561703895,564317886424,583647598553,4943988150671322,632508815323,651838527452,5344259238827997,671168239582,671705176031,700161628128,700698564577,5898480745420770,5902879328802787,6061228330686436,6065626914068453,759225817062,759762753511,778555529192,779092465641,798422177770,827416745963,42350324925871564904188193846433772,42674843479529991630971349867010029,41701287818554711450621881805281262,42025806372213138177405037825857519,41701525532058245126122195164403696,42026044085716671852905351184979953,42837340469862738669863241236420594,42999599746691952033254819246708723,43486615319706200879726026239842292,32905844316055538124449776012317484105282157887645406975615312872618500109087672801269,32663010704527321990584843273964544241951857032763889535458836321401137073437021738998,33877178762168402659909506965729243558603361307171476736241219077487952251690277050359,33391511539111970392179641489023363831942759597408441855928265975053226180388974925816,33270094733347862554418241327061050614147224097128363068239074115720200059879761025017,33512928344876078688283174065413990477477524952009880508395550666937563095530412087290,33877178762168402889080573172943400272472976234332156668630265493763607649006388680699,33634345150640186755215640434590460409142675379450639228473788942546244613355737618428,44623698062872319335597100512647165,45110475893359959425771834543511550,45434994447018386152554990564087807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 757162874945981194949340634159990784585180693750850598946408174509591259417770975221931617910420835808070141446179194622895426213856235359126528551721502046093564503983590350725639654301849647948673480002811682470787877133055058830169633585224393755562816844649269382113239456210326525595804053808804319098425505931443510461476976635655115346200700030472025386637169340448763748554160736739468273085336022729656985528921132373200447535336708152129796029720404798411178768895099843879971303245879607478574235799505493164184081915955944030303387078389760374066498080091543433582759082158459434392355715022046584161969939747373574930085267187631551838743775940726026994600198361005393559609096920601631757093060228571170771149423361304393600033271489045346815884722064308320531372931278063177798664420889622074141337151028488435340899390895435070019132156374397168145086118759820002612691304934759260696512241090629322679601643742265020191158790206576208731501742369705152208842654584575910007123407805057019609700400627607029314637507240597250043370627277271673159057941368447880311827291242063206207208729943478759211913140532824586950285030858922333778815725611247478975751597421892839333758171810790916639144436432320745237673401318395011565649797570659337854027025978776349151692140618761147261875725471572949286684364767975436026756494126309382300481787229724315274225037304653521566967108176967924570155316498942742155586005320462493034442057395766955731466124109866687162467846628031841472495819162211298630957396528007007706260917175826738098440817835275179661364783546709129718286087470015941497342032226196057636828269802615271176883603652832208137314427300562259644668376758448427804500372402178836052089975135213174862182441626699827819411956293269220295761528903130369983730853775801959211685861467973238138101526876877054434965419455770699933288641885720808325940045870362618307287016626756582894798896764504984917788890089171708710424900114598328569055462278933205180101697157869702466474851602323219897075685783902934070740462791599214735581211902108778083223790138650359756098916422687463953449831015627155147447641961714303155238415403767623900302560934111488557731265978676743549915646209987738930623946415324343401345703148338023537857027598540377819402337916504768891248044385768370805156728791279071769531222127323119735494647791419373158842450362692232244521765835313251889094288538050791583623816492829847046553737608263207232581098833907343909187417705208044821005734099505395762892042570195670555769454934928026366178623319198598443779337417868022512129147441181332581515253710366905765818274339101377322167700584559456765947553047594590455579721623640466236965508620148153008350856440097624831466925199867933815589324559393878209665450308926832576638174742136825402073095276739113703865141379435879092203698242934819893204609953810161005619424614436236301301510125811846254521216746324387556082679196136603404688571732023862678510724093287677074559818502965728584366243879303748104836600463836918999732858665392133363356342904376970620299305017601609374601223123148473995277313934496323807694530979131602119137104242587466953620732625545811946189487760999082643036143387817034559038935683396259435824409646203749339879039762199001917722018073338277397785503398356350977379652050927089763319218374798375392869616469500444524388345990564518344054383796682526075290000764211278711731923761421162290136958656675486391063367022785117424459693236664304427247164989076)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [53581279764539971584,39168001726537340929,49653582334344370178,49689615529409845251,138791065604,138791327749,138791589894,138791983111,138792114184,41944676733798531495709248820713481,41944914447302065171209562179835914,139867363339,42269195287456958222492404841289741,42269433000960491897992718200412174,145238497295,145237448720,145239021585,145240332306,145236662292,145237973013,145238628374,145238759447,145238890520,145240070169,32845135913173484090983542827729249139449582673925027615576193734814159350175010035738,32845135913173484320154609034943405853319197601085707547965240151089814747491121666075,146312435741,33087969524701700224848475566082189002779883528806545055732670286031522385825661098014,44218049870799285927118155486926879,1255007116998648201488963617,40501150779659655202,43780171533839505443,48320354115847919652,48356387310913394725,140938287142,140938352679,42593713841115384949275560861866024,142011308073,142014453803,42918232394773811676058716882442284,143087147053,143085049902,143084787759,143085574192,143086753841,143087278130,43242988661935772078342186262140979,144159578164,144160364597,147384473654,147385391159,147386439736,147384997945,147386046522,147385456700,147386374205,147387095102,148457953343,148461099072,148458739777,148459788354,148457887812,33573636747758132492578341042788068729440485238569579936045623388466248457126963222597,44867086978116139380684467528079430,149531957319,149531695176,149534316617,149531629643,149533661260,149533857869,33816470359286348855614339988355165306640401020611777308591146355959266890093725915214,150607009871,150605437008,150606223441,150605371475,34059303970814564760308206519493948456101086948332614816358576490900974528428265347156,34059303970814564989479272726708105169970701875493294748747622907176629925744376977493,20034295965824784470,130761659463628127885201756635138952867381783894271918419064259445904709719,130982542306672093077039463489746904701490893018525793329401941324676536408,27313001374957049946,36537499319772715099,36573532514838190172,42269848960903835281478738002483293,42513000181990477314493308056508510,42269611266746657269405941041076319,44542112777886345611356556604086368,44866631331544772338139712624662625,45191149885203199064922868645238882,45515668438861625791706024665815139,135597158603546955172326193821592459364,43893095480028267547037878207060069,44217831937731452542039522345359462,159525209876696388606557190382930499687,44461240662433752828473741698603112,24646544938501085290,1654001337200129182779971691,25979773156997535852,29294747940331788397,33871042882242877550,2275465061998144410688952432,34591785949463451761,35204271100739328114,34401264526974030852492955592595571,25963197756440607443559670334101620,40242836246231619887554211526121589,24649501524096189748293234977761383747092331191433424069597913964757007115922114517110,26286993318058866233089087030532215,231768110669998565020079765621071889429609315834020696790876100386210826527635853559634041,231768110669998565020079765620670154918544568265135206267790809735580275779190155350808698,30830976061325863755319075576125563,37159692081219339868212979138926716,32291636424574613711617968346077310,3169281252668908119266956417151,3169281252668872081673844430976,2614616409171798506208734877825,2852329912262680086762054228098,2852329916837526664636671989891,4437086614293784211702045218948,4437010451524426632295009491077,4437086614293820249297304688774,3723878398533908730527935633543,3723878398533872701730916669576,3723878398533908756916214700169,3723869935610413541557664487562,3763492480381300689683561191563,3644650234838872628229737814157,2674044787859293618926168250510,3327698894432680633322242054287,4753961791930654664802058639504,4753999269073784576075503769745,3327718239459457803828834080914,4912455596463784758257938602131,3941811461496542637806823086228,3941850147122770305940413683861,3307908780684068547398021355670,3307908778618033211142551574679,3307908780684086572792720857240,3723878398533908756920509667481,2931567749578026538715247286426,2931509719957967308410813946011,4575714142308998702820923480221,4753999269073820613670764812446,4753999269073820613670763239583,4575714142308998702820921645216,4575714142308998702819847903393,4753999269073820613668615755939,4199315081582879438439014733988,4199373110022220940639400630437,4199373111202938668743985862822,4912455596463820795851050588327,4971867047828477891952378583208,4714380351523042100809141459115,4833217762395335503453114079404,4437086614293820240499064182957,4437086614293820249297305213102,4437086614293820249295157205167,3169281252668908119269104425136,3644650234838908665829293299889,3644650234838908665829292251314,3307908780684086572791647115443,3149471793893482829642153793716,2931567749578026538715785074870,2931567748397308810611199842488,4496476307207549781085215987897,280485769175771769356346497237945358522,24014927634359034497631122274654395,24015571433298488598595869039925436,36348603640773775629365205426772158,34400789156790314666822143133882559,40242836263157023597555461481076928,36348603640773628055414814773614785,4437085405367964597072870512834,305740695368295163999969028906449017027,25962722379003041012127721604520132,25962722369331634563314672255539397,37321971173552990736608852999280838,40242836246231324739633639013783751,4199373111055364716153771661512,24015403004544226530929624579446985,37484418610013882726389100929554635,38944762048520955777487549300512972,30506011840789484866328297576569037,244597423605431251003163463579737823438,36348613619248818930118715507742927,8511596058673926703666572718112943745610810053061189261504045527237910535331271392625294581340368,8511596050217731634478622309999006241370485670678743232446565045414976225024299136332487994054865,1287202962678927056298359362745851655836206944544626898,35374939035030261663501614721931478,354244615838900883189965544579389298904,1101589328835269471332007800796333845693974470290086109,24710209926978243606508296092905763717884504035394193370334229269032497655878199449822,2896563935180329289225474785376220488997087,36997412994932236559161740448930016,34401264525766285750615235419707617,134471353372573996202513605735724408152606538602723,30506011845625926320801142173079780,353584789282056866021444330250694629608,1039013190027549266857549170635611562373634160044675781005731804961472672791190237154584729834,1481023850745019859579198114395175669471473,36347989610424589072672802137446642,30830976061325863755319075576912117,29856974740727514964384231824333048,252563705030931376126233574522846288122,32845135913173484090983542827729270094094772599729564135615963291563236892157809170684,265862395022569459069324686621476657406,265862395022569459364706811967606888703,305740289611161948329642283204863236353,303081428020921273522829946884962130182,495763044556198452788975565929649130612602624006409774046346123636119700936968,126832664761206925519967005310439137319048214499847173356401964192638450919759476029823241,30830530399283615249872336041449739,265863855375867962913309200399693519116,305740289611161949215212099532488087822,789934597633484797217825727015686499771841836015422750569937672467,244591987919657472651178308204752181524,212690516020761455292052988652118087958,1484751216796856750476003444640504124750828469446252824,30506011840787713996916018015607065,25962752094399687247816819930994970,25962752094399687247816819124771099,25962752094407951443202838046873884,329669314667782341296265610299314706717,3961659608259324773984574413086,33330803136229916358713408304435128866110184421802346452674016649926057546899938253087,38944762048520955687397962955102496,36348613544293942338457013966608674,110356576607101797108096338201424233487612941474085,34059303970814564760308206519493948456101086986446898773143446303578146653851891439911,2880193821469335973430541766318724724398376,37484091789007808107531414598555945,904041075565377921909525143115272847847696676619229482,25962752094399687139712835882326315,2341280274929994897358997897899396608465196,41378651200962255605644567039121709,8511596051213531566957479185102554917608140873328047367913847521423977502127901978323774220966192,34401264526975211570229864594413873,279013818128912914516444827807694597412833500152969656037971231076742734354962431524378931,2945653665003042088581688901435088437090612,200727544564406592507241439458740345142,27867046876845053575923487898708138655048030076014600024757470851133872516652774889783,269408099156957676643016064043400891730274625375017275,36997412994932088985341109347817790,32453885830526723783090145503746368,34238985495089327422093531833014593,37159860451945310204367207345002819,8511596052705501372532190510120713764076130039484573999733925046297825092752247680408453895330117,369546073282943220349425811689477052744,24014927625896553688260121381280076,751327671079381300143742187551609514912241527158020430,36348613619248819002193903611189584,34401264547527393225536329593559377,303082807254484882779267842521732225363,180786690887019922300633359198328101205,24014927634359181999515117696555351,7405832655303098032860191660972618321080153553078332103000,4575714142308980684023291910490,116933333724601831631168808249794883836862996289883,25962722369331634437194090674428254,34887794776707664004217072038156641,305741587804222453913786439643521489250,341258444614200906683808091031364788934652587824748900,2931567749430452586125570873702,168821191800840131848027118312841203506587338119529,2482843722555726864727908406820889285630314,29856826164950110480508988338772334,38944762048520955777467757552998768,16414829489969283978913743081716961676645407090,24015571422418008684149211246238067,30506011845625926573037906215737717,212690516020829156466243086382749718902,36348613544294680244259755021212023,30830530399284353209722672281721210,10544766676478624438165159962418319496776630366195948198267,25962752021863252519134941309999485,134470283546630348015702813886870229444198434118017,3049099504547007381474554782094345973373314,904041075565377929220279179361894662864181291135736198,113561278855,200727545010072261828227523482348886409,40242836246230734317731287641004432,40242836263157024156074383580240273,30506011840789485172577478068935058,30506011845625926320798943149824403,43163374320168316665386566115465620,23366871025125746707152700604684694,196739779883222726952794472682973567383,200727545039799746109219751006428502425,291120890849837898483242083660603267484,4437086614293658086717048527263,19148842992262549350840910433327521,33330803136229916358713408304435149820755374309492599015928916393997962963459111295395,446096283949101959950211494,353583896776798888393265819896591227304,1030085803425866628615685380523,8511596054694915816505588070439414349658828618591013470534423299342647066884397633071186410117548,32845135913173484090983542827729249139449582712039311572361063547491331475598636128686,19148843016445345784024781799430577,35537218121318102842157424604060082,271177440806128794813758718816857889203,353588683574009687255113186076496533941,14274088589428934525289160130143254015496198582,7716754806104179441008759000535879734540900795,1611651070329456825902422628406545120238013,289791500535351403996074101564446775743,449627134000705281175215284613473559766973448669447901487971665953319812504002,34238985495088146722386423364819395,36348603640774365979214356245158341,3644641772358171363418626857415,281815158995070158871328370235706612169,36347989618887069809970807240137163,1229735796255624064928539731932276182640379836638845845375660657116962146553444449295936955069759908911567,561516921119459500853753691741636593965705556527204723765575246831879333868917979379343435403743640473753912889219538,4157629879249824799842310366149163629895152215372877023579491199959759826521070036,150114232941360359488302649371582190639877551620195130301844888301646300670577523874509721354859092438,200727545634048443732645679314963470808,36348613544293647100473241506716121,8511596058673683855232752232725997309835848492773578371372615091883847565491197301928444302891483,303083537579696611560004540344373090780,30506011845625926573000522282572254,34401264547528721391100839246731744,30506011845625926572996116450417122,34400789156790462168706140703267300,34401353679210074144911539691100647,29856945013238510993142506262534632,40242836263157024156074392170273257,29856974738307892383735678217132522,29856974738307892383735677410908651,1644360053834293268931615558167771929418221,4199335634355046747838459714031,1644360053833817841928238240636792017689072,904041075565377901303083763644125965554756691874290162,36348613544293647100473243922864628,24016086405474498940258565040118262,329669314529129430118826156826532682231,24015403015424706445376282910923256,29856974738307892383735682780535290,11280538132163766741813152849324060096629971088140556179964,291121621264178891503251327662302108158,30506021744310094819754814138489343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17606752065503988633816481447177306868627713577701503138616214492364046356711578564338163074613427858639003228156303510733866320732614623998104754634423538732963267272353865211377187075994846856848994254516021830356162511716540863127206065659225980722317873548130123018730392869458122889107831236469218350376038535739590909657907610684887782696158619596303844183453330764104744582591931881017427524930070552622372916337257840265323304273646402990089172978704939971278238158056670884140504855960593224955929159539255087403221394759403898399680935597940235703335905091140440457836300006867513676299852458070346611816656977903811786630702523213804756027993505342417342455841565969510835647930877231998626710682978053070347942646736787806482498173944720433379604625433334691685560720450156473756669258653756884591794266836310953534596207365200596489706716685909147591053899988814936411302667247727066429203967781049498439770099623754199897711158737419877747760503821283781722379555654917623113054058434412292033605935133349244669317013563961019824489195064746034427623499827223152903330608643787894580667120775416887811316776579734814562475202909056893001910459720734972469430136761446015533082555965524950610652595256019265739137939204917428339614165965784997168312796865402764953854941635877158814658107014069517512422919002627156484085730177898938181160052348415499283544956203412432251288234956685900392093918769269633112517757243459240696144992312028888393277264698953409143637363057938858024272265622054903563637208798458205270004002037663050130089646674364708899440602394999398926953846362728482463148982626932363402435345219033246926884476690356695104398368335447879314935060014718962051228615434800993123279147131998130340551513486150911391130215494799654427581632085261526680995942583065056128287756007728173469909204804241444875780601032858088306575967286171736648747061345175426003178674350450944888264163285624540639009667429721384991340893073156757680493770839367136616580678290771439144914507981553383134609283838018302824961198321897542652870072762376211201331019777042103372619700106770861009598272003284779493839307852510064117407560227303741852391449696072295415091671135684017505555178084138739666409376045936533495235094134358681851289562554808633864808870437571885295112979888534829887004787474287803099706626979495055097965816005234499383760549340346788850797812310645402546795651093058039954699905725553028998266944925500168948597184759112035691040870211351911520565532710604161259556781467321980747071845859011752324061567388254646663213096408510711799333947370782328749634520559168015408251866606155092177427040611688545987310259462476712481371226640845578269280219037975505150179672509446959682803406511439561279794850206622056008115576052493326843110617609203599720584081155412794714083866814731850003685904766157884037367232740482242576638005292993807447278046524372109859819374231748519146389971217850116276143510671138464432664299974301900062593842935933580822897027252947248806682038117238775253917961568171522026728829188070738618084652930128650946561915925661553098071466025924423937600419377931040801364332436055262977285836930548028012503404811837100182646708642681509743674414958376736240633319410868442199135102245178393453437728135804988520947981421826608108741626583004070189326121329672943968250859244389731644966868394982501336467994471734267834161292626423174204767433703567562550701300829430889246920476577511195898131541585214900093466140239781537816843904268016391635883249817367905703127745128184041623695856875519988885383587176448236382654533731883970952244708861836855747239569338201182059788780648277068670335175953888714304757892777139756845641840385871920886242071335807951792021010182837792193937731350920389237145019284749410497134466123738431620841284539001394700337976190835365766366807093217195945973755368502211398931022205312644058350138891941544514746443933594094269598061640447156655955671514274826775965641845910505884587260761121864867059780607124172776659715435971267678624481322776025264113951369635043827019687508303771004685176767411543330524144971572444128812572196689291222286919642857295012341980641163904961085888178578954304436997012860853632425349889000820941904928786931864317275340204801824354964189583702661381173705479863725904639878523131875166718)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [212690515951494842859704873955001113089,3763488853013491957046961412614,353584464743682867896637870471059151367,265862475865004573717246933364547754505,271175493397689143943090824959410084363,3644650234838872628229469379087,29856974723800044570455812294875664,24015571421209230582608956893567506,69726994843389625428485793213242194538132232226814353224197908378820505879914974888959734808420194835,29856974738307892383735677411695125,206045106139284562441307294615890336279,252563705030939839788697532302248221208,25962752089563983933305310782462489,1644360053834154618443012178489415758813725,40242836263157024156133766066608670,305741506674584039602324779197553580576,8511596050217428040577595154441773912685973343966209804736701497289188306675685298122830571280931,28292005697021309206552705764241962270330147493302637483861182829050326620006709107236,291120891117240200523801915211908848166,329669314667782341296247591502758713895,24015403004542750683297541253536297,24014927634358739277657348667316778,180789044280397931634582743388680100396,252567355864666079237446325994346945070,212690516010915964745421141548668557872,57868744179562830861597193530148325863003932300853175597429772981887113778,25962752079892577412450068075026995,3723869935315211557992236620342,160052628035310840800899694694948637877842930833979,272548616055585690045794244471824945702995415826510514906468214951773502005991054207523389,11280538133259982205459231384879482356524236259778277808702,29856974733472189069193388112517695,24016086445376134735432812776856128,24016086481648780129022466124454465,29856974723800044570455812831877700,212690515951494842859830994535776787013,1039013190027549266857549170635611562373634160044675781005731804961472672791190237154584730182,212686865157322237048653658938628545095,359053624936848659371366986,455767690506018993347861070,2703702151933648721566110947919,3149775534528224634875548512633544079940290266184279914418147609538790880548657745,281815159173344404860799690075618581074,196739779833645886687998519554443844180,36348613619248819020206098801793622,271179956003212031039719917882912283225,30506011840789485334709255087102554,271180037271499730046202059476307810907,2177924134394696958790757577728824579725920,29857420400348812579478538015906401,40242836246231324739686423089125987,22068687851210498055109441380162148,38944762012252443193167342312888933,19180949483904284944765470248493539027223747175,34401264526975211570229864595397224,36348465030176330186136438178617961,4912455596463820795849171540587,1592496034794543162747830597651944646410097406952675951,181246185809012860846400984835934952094240628710007,219332924006678526883104638174404876920,69726994843387636499842460690422849819831624310733091258621088498674756274315665949941175610812832378,36348613544294975410161736666749564,419648862252069464988809797423310491204743909100601876720967064283,36348603679460730058631044003568350,30505942510102213065038216379013856,2901971892952276043554826052449351789288161,3676065964381460761732859306502359941973363276351251874291567087561454084053015273,1110806607910063492172831141099731719428842,24014927624687332720740317417151212,281812644075325390720066467934923660016,281815158925738261787795402014312209137,30506011840789780482614431218178803,9024291662490232695854643721978398610828715440780866493176,18912295192096082974815178948277834078835972857,34401264523347696187571032771795706,116933333969600480352173641170382078465030152788732,43162700886831130965938116413823741,303082807343626238195071916825347627785,40242836263157024156111775565617992,3169277634155644630609611987790,24015571422419484441680709083732838,3169272790188170816862733474664,34401353679210074289035525202156393,134472424053356800120242930429734680005809680685932,15482503024420169075149475492029532139239932513292897747048226443218411425250773408629,38944762048520955543267370710375286,34400759437766595860423767918648183,4199373110760162767775937895289,40242836246231324739686415571917691,149554945381485800171106412018176367485,271180767418438420582623331999615294402,8511596051213531589191368465768688876810055066042954797072276897913837278778426862114759629708230,231612340848771149246293246526167240128114587234538724863856739758056883198926,3644646608061341673967591005135,8511596051213531589191368134377017862176161425171836727550246428164038105966247390069729051909092,126832664776050025063624503230705780159087254790432484874370067525595125833648803789511670,117575407598319123706399565701354483117309459586378655636957162238955240051085671844435115516412337151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 98129363537192403883239797021236271401956862301743905506382682800868407244921253580712022736879004439527765666271268965768790048779467059651637089397405463166198948579507959068501597748656428825429526055932650470882279935589573312998001383173702183959879582929181424064422199756055860499734870946886535676792714554751063877222140892309743546403307252652805737302865818692248032861098898663828612641030247055671337996772971159966997687703396203471519597816511028966729543885172902153887487824902353183579279364911081515369820936362004247067360758037111585893823689300155813033517210048664870184921319164488718040026376734850047293876405353451120141495293372756169023366379561122212103519436238045524814484444632505862862638962347492821894503177615975076958548503509431538774301201297338266185313387187985190568842110257587016434843063883176743998179073903912112509467152761325085166199767949939572967730679554496924311566077277102925196661984964180246684777976708874253757954591570812666380035797591674069025578700210438642357448341239501076116727275816710023500846787564122142456106340584210197097629156090387399662342442701659318860999976961365172788222950343882957199009597161421877210139421532779899031707315898178250429955631605648295779946337509424629451394191377190519906086301965217447788016238818277968002064801531498662897648840258198401330335111887051395982790307074938796205733272880995374481357740057650690250049314996053688573405397531849925015635904091395419833861746851221488887939409835411085217677790824987282414327025070219039991031432192382736316858492864990297721231459289634591684994791951138519306551315354696531270303590843425232964298627291388535715227562013295865476617036589871930896401125854843940489732687296956102401373912202103705802760289599961630697367493138543711165097700275170898163939358287124846714613021629243857817899407790838251372689865866280059699727164452906643764695705707379160595359874889596961617828106497635052357377824988147856486604154470919458971489131835903368450336346583722249292154492722859897977217560562262079393959233624942478906045736249435213425728773172406838145930199953236164562648576769091545757150330258998673164067293397146941050284440869658297172627046301978524195545725980432722607474619072448616219725997759024607243282071641736633959246779627934304540126259756127211954289351000725642508736300843333954407298136739929066365730412153223454243877642070357709256404623008827708790439614300131025855540496873942849705040140891080804110435833224231457746748034878804431582201014203788512174868497211474923816768994913320051085561876440385409309745676332420278971206414569696047509204511382393387471745229366468939135716530211017694472539476908329710574891847257350851997790170137556436066828396967815811943705923106734140971802002335292583615067101614633139575540139118611720894202563395033804742560012027120485717690346166829521231632427567722018690815093821061345775441547356090473974780284512640105182555068756503094857175371546639162221810487750464612605951575664058181934938911049556296311994031598109568786221082096997959075444641026102065980964538135052685850902122118907909555042206889706706799958738306526152790144391335050195713202347860517)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8544987156873485731385408036608674400161881332217854302704266577019531725121812180825445949873184,244594665950410832887183539187656170549,15482503024420169075149475492029514179576080907035215438765872547201618223342786026626,40242826342710420034693485685021839,8511596058176178471361429253330445391877717261305416983152235112333623915744966986287992524611065,2525822059446141796254522311335577134486967935522488557051,57121234912474244884330323528948499103112005014784975690196640345341289328762337742380566590426267683233965645311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 490047898616637048978337723522079418805889547609225044371433414536418699685392332141778333672063108754408465950783631139144981419488820754790856125632653896038501381122953747450968729773319788447755043491918361779498760895034462198702828042586950754929251304702790650929808772228754705699122290567608364391964625505157060202467426721074890468672407598480523594497785143875109395667090688725375230219467113090971510663712069627902848821727565515338375929127681453488183094777574866121454301994383025658596756154719253521173507176456773326188969879839070779820652336413313880109386034722557675401097716146457143979517979270689600277053315669040459538374215735187404881499913714661461089905882479417572906273342889910224059533405086879019251534403050463618574158610438002029909014113036270455808165687428655115721353096605588596117742158080632835091472686569169470671162189107104417422690915132683805077132988764442069498677763428833678785840000929248492734648919810549041782326205382388490119903560988105499979716983980907890672026312708516764085607581389331073711678600230151229712211516605328108601952415319350617553445075127649816912265688164693448151123418372257737805029285121360984905300678297476715983356566213889517960683792115519369408385015314410875527298619391554289457047962331637173532733531650869606269347472875140889366033114262984739157252870583830962149063144311738755087050552097073923521799468600526387219653343879820694248907581462256697213595740612156299421357592424626974417171281171509947358092770207591188642332106003110482154266794024182893375647200297407858892559256631488207102036281640783312423697522561346086301104421199980100297043241779592955515878887403519857480764489858891192539021286579989350177321115328447863014353047657740069821411949482553673360755063322454093305072705507103116679848923163691662371946906748766690789800668540523478745933336743359922107702090189130105897732616429192407995759390832550810912885433041426076397830189647543139522492251011524186970255828948330111254345007235055676988658258926385575020619692739749099861462528990488517155712171830280715657763080470098987756602175355322648457437689465062085478822428672300056730096542809003561134103089769192801166623804125690018149566595190974615315187864237796369489386521055121375584691295712038258563522451553374275432738368670291580979656244607383441601828009367824763048979293400109704237428011984198401625964382989218319049359166171562871814093529229487699350921729011636649283154573864787519614963687065561834204596650125997682425739424785350531977011924036755031162315417964293812630129556926131656246850022756046208644827496970219386265712119944852383009513111680894082728403449685828065045941531431228415413)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38944752108732128964166139625086488,272548616055585690045794228014770601831945186762903751272044724192893577695242173554269732,2874765256281948936106044741713923188006541,63945647937712214577762813497737342270672702906003,265862475835275876673440246468148993740,271179956003212031039557772898600754907,15482503024420169075149475492029514179576080907035215438765872547201438039775272607589,30505982130226771129770626296586087,3723874771756197643273661882218,354244615838900884223001227105633673067,41378651200962255371417799433363313,3383679019506195164679838232448158383390542095068301686511282872754036,2918342006501010074058212544765454460198775,297767842768886324823232579614715322232,36348465030176330186129841108852601,2814859607507362968965365026380577339711354,108524258173145935311373692187889221404084943298441,305741587804222453913786512211288924042,10397712944839732758694814219043663098028578043409517879180,36997412994931793837440328041504654,33087969524701700454019543179612357680527988942025689103419160724880850969143411122064,1030352308396678145750697526672746645806748805206120047777644735748167247202731175996023133492526673141649,133426356114,4536115777825355249546074103699,54455112777958980427668,28292005697021309206552705764291002127637855936770104588729992722926126271916584378263,21905774902143333542426947486850968,32291319492581300620417374741438361,23853123972658047252902510973788058,36835133924361464179372770690441115,3169277632975053047279622987676,4199325962653197797241613721501,3644649027684030461684249829278,4437086614293694133112160034719,4437010451524300507314308259744,3169277634155644652601455583137,4437086614293658086721343987618,3644646608061449813135206031267,29856974723800044120025480812863396,36348613619248818930112118437978021,32453915507237153225034192329908134,32453905642403350847595833983246247,5427397541800995218319548555176,5556111869978225804651614347177,5516497788721093635854842372010,5437269626206829298261298421676,5476883707463961467058070396845,5397684562711358952885683888046,5159816296010221388152397012911,22068687852418981315028874801881009,24502874092334789106400322591858610,1039013190270375465882029793754811321979837477855348324037187975897280536908231051836954943411,34401264547528721337057643718287284,4199313872657059819408840695733,2931588308253061875310080958390,25962752094399687139728229582413751,29856905399157844589160423312760761,3723869935315211555790528487354,4912454387537965128235332673467,19473292221276414624823875779174332,8511596052705622870862822999002255988288293382700916045199232997185342781791254755879975315218365,941986670667014091919866916442417301561278,265862475855098635551324661907005349823,16414829489969284127477428128339126327112671169,41657524977319446616675792362226858838780171886530,1611651070329456825902275018425158424862659,22124778541139265240039182719230334229374476228,1377018815095212671564847581162046185396555404418621381,14274088619335996136739946431877354068587585478,16414992826172372935346372078371774988754132936,13471261792859105785240637401434445707944927177,110356576607101797108096330946540970069349691236298,134471353617586605387207983495646167346196473487307,18323802805699205744361812405286848990132832418654689567683252403553873422266456870393179478073292,153389468671458929049673003063041277664072079627886887154045249519108592234899277944825687513491840976,122047519106602082881585457265569086092315010899921,904032306555553959089378864863612351303845885512196051,1101598103331327228727746741793955790030711895700283348,46935312964442739410295144350801615480106542602175442372826364424133976022,43829788191502278696919,55635704398676391731160,330041766593454182076882905,126832664776050024732313720285203529026410023964790149518193071240650695775365774186029018,4199335635830786269336103493595,1039013189845401802606561843377151998190385753526897391353291632537565367531181636310795722716,2003795266946437167717275608908047674515421,1742442454764274234044086929946928127188958,1229735796255624064928539746775375394744440478040995678866940702934880008480371488826924497634963628662751,1796775313462710492229787414868481536008160,16415090908576953839179075725307866783522529249,11770942771933746280095456149244055910325951070280915263458,862311481966456641026256861575338835238032302225819112693119131619,37484250253795317373506799905513445,1211828227759144353534296108888987647956265469772437169092094572486569630358022175092575908876055584612326,147926982216577347138793463987423189363808782373130052260652281694730389480874077146634889045703303143,43893095500582367861899587016171496,359572968685800409627670015769797959658,364889718409660825759134713597160234989,30173966186364873789071525663656007746027276644663404266006186266464019939742934638576,32845135913173484090983542827729249139449582733817382811912209965327261263864786231281,40242826342710419674392322165350387,1252389994361004062564640208081472282796022,24096740695467087333124574486208504,388070205934956382462779387,33103021952493062383989320865030141,265865153430275555696502343447651557375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 73242511194375362451228281032330956366059351475049510737631697348227556898137358146774428570332097339458091293070873656513046125197926285541169354331818959445293367070568745938091070269035178870699449978503721799001432589882796532489636832493282413664272314153067859673213403756229628745101037741437277611096348157387119596610333749699084405459592333338006574498103376992593937302045813196648764825088776921349958782296162373747798072925780308074505625040749627511792495125494492552363332313558060238817471016692293119264039114788316598346744308655037168748123329152951506948518355044921858880321640356648454563056941134916161844130910158705589684015389651771857025965295894595616528786917547303314030450255355505971221838058384985775255743504021629391375969197360467405221417547982180687060797960527099147935404802024985198937446174567586014769050660441511653544845145027357205425724952048798120692987009612959914328156571915766688033888895463908375492774572375119381023768719389278212526861019577617830933344255388487741195057695770384994702358500179479978096939627241711390582749183208549160307948003519474185577541590807093102508559705393443398123475995876581535153439211576520758507119681698008075144142855434424344743737912703715988883277184929553312088540294404607309009204197299472479730369630428962380935770310340186862932897356147463738113739383246137085507024048942675038855976514444941808063620771915052858916275316845482810383266170390074114677607635666362849547641710563525384164286817988359406608105706608003075700365026939792075587636023523346432000686609088781245497741671734141405222680409198121507075609446972231440422252693232342144565287961711610386068746646702301315360599615389080847615261173386905464999689596170148084490669296839558082704459897942170311736630810213809854077564045486796071895142203773964513654399847028607877174548506532733483965725073551026509254875520961194495443804670335569484745474899574893310318010173996653428962168907348512030931885950857055958203267417825183070021127093553615236412030075274447255543177521001525311576227355406705180201332818432940450018151700354066285578604954103389041459364827518474910353226097547311820224505937652472312936435377754027534728495556536115405546122788764996685358385551651055751673497231855778578498255763450977605690392478196976574722980837830467001195710271789929600500491532345672017451004363561706714204861474853851197086145164431083111657566552757967193985426948762517467108092369455569699961130590793607440857227732331732744701697915401143965428252543714468936013824697397318110825902443289791780380844435345491232288517234543017924398020626660255606497036441612303795172474304862429789136422608943313478516715906344744902415600852104743582408334444092502797067718351721678669768560058168988135588137314772674112314386477030654246890606323787831844454168767194104576206091707948941255325119037168705553040013110059946187342258244161745365422497969219876688184721082870305081365982571044986024950443543359513920930188821901077721320276905147842926035092130617441614863524419017271862096681083567236671491940913728810175115096967426938107427675404557772599279786988442065781801174780119179933931282486619434617061650897096540683940918425710850949045530178398589466654615464993345)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30506011840789337598651277476896769,37402674907395442983173379700596743,2901971893439123215611988925883110001844261,2204283806928654731963660911961659666752553626320189524399351355321749021157260048243321380943,36348465030176330114072247071154256,40242836246231324613532849448198270,244591987919674398055284643804702351488,269067353400717181673337186137374331377210067139422638248473378274605621889906173592117377,43893184654028370315877685861261442,25962752021863399894898354881601667,68035915874390269927567,126832664879801548590748792615775436993858970745000580535991055379555153479338491438538908,99063210141,306405309306735061337936232632147517600,101210693793,26043881732822559079732126999650466,281811021314186371730580589602096259235,4565833596455534838465156260004,25962682755250377395092883033858338,1878274002845172221564238995779397099583182104491996038608150279411343699299049455564066234784,126048834611671279873599910413926908767239348024354691049123713941129065065084735430418527870549500336,16554938541577748509902753211105717700634394954978033978822415620053342144155895426903451407327665,126832664776050026057476003498227262097957882322496771309357218201040198268049684833608115,50910718860194104151857563727473182148029540995154695362979396153609986487,27988463682609161494576246995954323121846202858886667448220762338990299998434643845560,27988463682609161413666787510613511322165654386382723788181235946533588692177041924544,126832664776050024732071065950435093731242341377782370810872261528776255928191635649831361,229281494487934250300771806552292984562916025793600030173683062366613679138858003464626636,9927157977628895467320508372203657103484569491859389448665975938208479703447020965913542407152624521705955792,126832664776050026941142181989442011932582804449615936128563920869596005015502171366597073,126832664776050026940899509557739179387192506271359406476310973833402617800576900064715218,126832664776050026941061302149440560013198803404354877236543009436328383298058860535849427,126832664776050026941007382256106258733609469374180837975195735147483302153096653315350996,126832664776050025615764210973950883153872839295945011979794481922323195595170327658865109,126832664879810595068792020614178149793332298201362588777367642813453430448138713695363542,1039013190695334286055414109108432379853692693458568106241748061405557835393501251221061738967,15482503024420169142549342159906113666243618624584292122858733603552869242534298231256,126832664776050025615764210973950883153872839295945011979794481922323195595170327658865113,125775428271074399183126646861475861731721407981279085243309927359439841834172071738292393683764486618,1030352308396678145750697615606498934248586087169116424372240212740137500945886259738797225820181164564955,1039013189845401818891260252218717985687707104783947136042123619595817142108887440780955853276,1039013190331083868764194214719378128206745338904556933872096846025525448682531979984749306333,1039013189845401820700069907819060257718683302333875002870650183365156684482774988797270663646,1039013190331083868762869079420794339959557865778999744985226233102868734463940775333779841503,126832664776050024732071065950435093719266796961492952299111268009499032865130924392686048,126832664776050024732071065950836877306109639481140842212911593288524263470332042518045153,1030352308396678145750697615606499044743927502486013622815001546890093816847722675521333539623327770976738,126832664776050024732286758691424417082630370389399722095950648141170486540346051994427875,126832664790873224056382108161786088663183820833464423560682533688618104137017340039635428,1034831797880997086529227667251988222341831442543403211817750611526769110284581021781934135706056541708773,135618089923703613646759004222647618827058404372044459454593527456031854885043815116972066727998366182,895967623865973225473573294488091013306703880397938879276398310819326388439722416889326592011626510131687,109371047835201809750192052549815797522791001025139021522025049179809533498382158363811839874137432552,895967623866030263477014282805646463150496241764801692494738987344427470690094707697841979682485348442601,15353445833871386619033109773318894848970787967276052856413193360962103158937534665291357162152426,15353445833871933009485864098747199284759933668125285784714966735706633854058569927373678155244011,895967623865973225473937693123780910789195064119300001835755378073161617567396826609924821683096527151596,8808065092665079303205301882297595324229084163431070172723131725787375493121707939131659563685864988815237613,125775428271074399183126646861365366378787559182832200186890993125222486462877138142543531493717811694,109371047835201809750192052549484459778251719662062563906605577918830532993429134728019076504174567919,135618089923703613646796059503105494549167378968375311644489298607007805968533785733222134319010652656,8511596055689562289316114545530933076572772407589502444174378601005948059785524514832620298805745,1021393329427987301754968827260492047158040554277881187652027920669297552213452143328424236715098891198962,135618089923703613646796059503105575461918475902996478357556157043354550206248347044482289142335644147,1030352308396674071678744946634327059992258426974794514658683197179628740655541740389658425951853308125684,1034831797881041902315717852932463693293849443783720001902684451531207076829574866137669238782299461493237,69149497586994180075453172662527501392145115716985160882940962583993607305423154972341718607770768103976298717686,125775428271078875213708205030090201909957680604659223261409768071720804065694673471415702666994622967,7339766774710052663082497582070014125810783131798082361704789196813808706220526661080972862359369042035319288,135891462873202791980113059572849799576207990111885093067879494897410716818065740213233288179582345721,7339766774710519918403701004743858541441587355427307122646736499985331883030727920647589447479258990485021178,2236792334680041772747485436939447655928216597265393227704898918926433151434887557564522930683,124681802908685379958576311150686945001396857749106550136125143581015698901083694070941736071164174844,131243588474137588948081533509767882522040973552170350960452545525417637080333754373825099734901170685,2020866521188689999126888763822020544414943232370501600584891061266471087089154742731369718270,124681802908689856171260843171115337483109098856905444006011947219769085445893979152682958178228478463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4424839867082020278252269920464216866399935432628044122961020523787011841907708297500064364022868069959043704583455054316289130703352131273499761712237317475094868558904130689405376215642891575023951401564047669983481093047491064491497535315262497479068308174889924763620462552349030952949353465635020346439638638270280058893632659412658158159426172355793545426965736182771728307022662186077686106074901514132883111297798488273274893623205308838962687014488694173699684596641835116210545863735978631318191707827026104283549392295206788877200214673126935428050420852830330061731577118489587752681581888713148241770386974798674476161375034172070849183312802682400318266186144417053927288454748987684325222989877332502550093294630534969953648345652506930586000458061026322072121406490471186656641651349135561221793236022407959202762706525667385679147709278385385751444168013054494546357473608855351719065826459791011950640525499322291741393159892771957444882754416394084795950777358327725971065881434172930642621069504712289810033647910100548310686672634957821035375209519995310768514418932617006744350970352993918377107103514774369947969110827422443686277435893407661211154629411900458068059455387955445913553806832142408274687464451654006392520808018433668872326477296609155319282104438253910471857173369442990272308635060564923809117814795846898694978614567048568302018090046962696502302498184880191100362985046289726470060660707976792912877790151371590753211179261359627428048932523434750160204003974898608627871872790178892353035166264477302829745364213698230499546867153353307269660018741539928135304075240583669870243137623878377984765249098809186311153472435686753867493204351735984674080727753582811546338028560129925369261514023079541510448834350559358849290719713946083434079416808218175732666201831815024379672048791007283532398089181904999752679166016391047677924377852918318067154273635851427071282902643105341188538895397475477180115191191730862676680705734875161454271886772529283118843053325522557721260023124052897218700082871259176776133207618100370823305447396411430153132960934552823097147831694301120124754522514883404351192024038234636911074433812636951012297474639359269396149717146962426152676135435788584880849494830372012861602030972322846197692326160640444664350207377165732783680466547881260507221737422858568570998290722194605198894425467247721671376044279427418598438399411996308999109428485368529102973256231382088671937126464027434350629142818224212558486533282525951136980552365420968168914502753383246391540541547122012198024528524522497689613535409084208642175568713018929324174063265952852374867518731335286961369748556845315671562751463956403600249817494831595635290854746802653810352232838427599849617416905663805299277402837403082573582535915685455767774868638995901860624798231516312775478348257700504574165374180664580293766693217619191141790489486339122351306585954110039793060339594414137068678091217534190659640110409650640873685061031896511202231287761307744051800508626385296040380822376430267558604616319351010709521194353958609438)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1878274002845157384798179767478620302578388341607492083348901588153746011105134382822334439947,50910718860194104151857563727473182148029540995154695362979396153609986575,124681802908685379958576308437582889532559071379313973652099960650120967960732691501191535254181093993,229281494487936062202665893039477185007707909091804451998864209440839085691355266971443824,38944762048520955777494148786430577,1878274002845275973088097565633364073141340444813886063040361229811664396105721173298531902067,34401264526974473574346326309708405,126048834611672275673532384746127427448617700787262472073938511686362328553636319632150697258538934940,36348603640773332799416643804242602,34400759436557670040780546878186272,4437010450491282843585693623139,36997413005813602061590875504649060,2510060994916229661596928086083300108313451,21905774922697433659117078279463788,40242826342711010330506043954996077,1878274002845275973088097565633364474973931224176871835465818524839934814408068922816491266939,417060608902736434106238892574790416601062599063257158467255835973953294607233,168454522594313792959526789841863593218182282847123,1878330697937134407230631295439656634157172329653359612706698630489457083722025833862292153267,1878330697937134407230631295439656634157172324903211671548515024304136273810336259423414100920,126052639354888233484561052239803737268351432176493445229161996850377296060948153815257106339829228533,1878330697937134407230631403312355001285564593523256068978549148370946737789063310450962310134,1256622849196359833402720136124121311050320256150075259291850315843820337152019856749650510950577706902527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 716552592501992635470210710610788113967892701938082634782821010558335157022577922478929802136957368381435086572761805905664264480618714215817693501674654279555377211820384065276630861965039095530983693091795637000407447653730523200979284781022829126326461269393477977571118113184685001212603455101745249941228831261483786191842312677796414294489551826566033452112205986410212247161441120188566520959368300480768399877214524415282856906356872460957458264187412798725571225177085599765773298455416306488161649677927067242767785491517185445490294797457239097088076631019916261209208032923660347015142629186107840848898586171908088791107487897817968708711915823457075772872674449134213183789695328270348319461859576111834069327520590323477533338443658849354538371611378533726464411525291542803953360033176821735870187962563265991090993578071380035757024981631000899387630449858860267032182512937713619329274591998684144703260452142420058702177972344288838711485314121593020783581664212843371327770405913560982040363766062166189917605564976821765724489300787517330413816195146853280130473725658808214973064253592308128440254049053045969607238699578711820473895414715501904149578656404645658782187907723581196277523502125290698065436396727930378072671961021987004561486840335670039801461079245020952168724692700271396733855918811708169343535722844592020304586571458499243908874632370640009248751576254633791343589723853105182276928239532215654523095950574104242491791165582413551908008965578804744446807176607928691817394234226063124219062213683138292478958196067048385074532664328442069227368305733990562544666695891544053720665373847314374982351254922551757952514991830468067075974581582155231170438783417926949696046317428025413446249586241427780111658989654108915608935025771632300176783218247619157238560964735653950127339415286912664296553701387963831645533092037950379389568398325599341868533962428169501330707419011915959599809588427790059155367562905886091301548828345168952747330853933186125082436169687819291985347857407175483729646669074666826430233010635217633155997718556574776863340562430239613443645993576666330047667923089803325483351341261499553006539323469069385544180187620808192277565935222872239442005865921250278049844249835368064210771559138322092658881183883331284240139914961682357508463934587364400991242323459131933185651911078642694543938063646584757498135287621438303987898327435029787601919464737154338730136745225121031349355881969714820058474666297534516899923905114967908225387293248040858651091542417214122095818423985313820775825040300957882378278553914704692885113168314802834033910741559590698929878376569590488593262227645786581805206949642317520935067761446361431728643058433650625763646108379370321660015827018866857508243595001470393626498642445118097663989281239323750044435387676483316457667772108495264768362955329941420135459965473742405800715902)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [36348603640773775629360802011063401,18057492946359539445653499021875274975089619820234444114516069343486979835159763309734901470110859,3724005336778040004302822155412,306417559921789638033108734340501316934,229288415275529102445145421806598710224264199817286580999574587927751009986613312917448157,18057427761208296742098738431640215694682789094789879063398649473858744564406804731888044910323169,2510047700688962453931276047807369075893735,3733781919438451563085982213609,329669233399483760924227053562556229098,208792330481744547802092396474198057988519356099603302333968582596438643815801532575223948266140304265154436681158121245345117146718555710975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 155116796475134650902557835779629570943097891627783892524313926247401442537722931843799435192321203379659101107739712737673527158688489765201470918403656943393307557191328626812933410158807619502547803294430969239638560616556287744907923526773013421704082274485310455709821236516056381560367193033512404543819258492121828400734373356195554310493883843523809159935168181481824814199359898916856273373978996202064786245300112690739389552493731636709460849388978536760825290752804194145639734347063948213685464089477217742979979777242363907663840527340756688221800092387153938781804490220056739106310150551285954098951925093444888026298684025570526259911555575693397796688999633104204576580092889309703686292435291225014213235463266319937886264238156840525621059994967213557411047971887631188465922521794372504454658930096395499893762200353091124641941619032447227771321462224914873528009952422719407949486287389917714776541777421337949119601266659868546979943832503118339735256486618838357145693662339422919379719021081034504220756565970231671664749003261406128302037756114774917191677932567411196319538361722457275451051678974047931804380207465885502363921011157885223904674665686382891319691296487440969772153911680507517097647734653485527544845600782737611904131944153308516034477651159841879346874891676964129397727543283806156315442772161582482561094529691208753071795820993758061112886742773266475084538062274267966337789157012721928410026430225565841583959890198117797531099232313448374247197756556946187464919345625239759110700478279404873610986146717572872366197931434670112752663741327404439758881649547182290548689737045190631634273655750891752026378250438165461109174791638767828111096575334523600470999496660529995611184736738067760132375963454465287024464016628632007651083526499647963707767095821019383774376202686862855956069398650404788493708970073556697021076653751685011222852281119639234686930072048765536842978064538353983320341081910204124423866565199070762446084117653290756395244905289948844003794095267894443647259698620398221010517249144263746044228759131340770116936728335875209629505953881146561206054258291391063579153899197017411180844062003891107806548513962620954714087401937251853719693572904571622030425124955807807797295801138241522632902755124717640644948731026527887066967931050924871336480227990835944397411228557369585959679278479021123474222122085861562120075929379721910583035873561417167614219091379076832971274650573028660952138241598776328451225079300967651190486411240287393510444867938566750400952023329701811550040062822205515912190548174708863334358834730976351810953835259983213429647806541713694490272868959597900615221230521502933466018533219875996145213951856905697720143388978925647510399546901651397539595869470439075242716154870320265463741356541396422846761598549347903521784393232846560)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1229689590450466052846632290636330584706696262447673429101924321566791399951789681634674800692847299372611,116933333969616434252208668891460359412122296526411,23728934877907250036687133182407866278515844685,5279133648366686291943709845072,23418292496182222813163315893399616259304302169,528259996122553125859839694090074859684572028957901408817184351845,271179956122074826550266030353585808998,960911027232220818239393647272359377425656651473593967,1481004569150229626816968326747570483340959,1595520254550901872460393870129360730479366339158976171,5120677323338031513768032315060,1878274002845172221564238995779398304835782096267735088246151928724723302851409891970112399082,135618056532604915793123354305378039403596963471180059470036579250386314581167113427953403285376968428,44708509836058371932858697249246214731471097408309858634895017758779655167894088051434989676654645175483963511474471139649264,1229689590450466052846632312880172735906394324666505853877527622976994851806969507920814479941907779790577,23908908860643646385541535818902004913338099461,1021393329427950632620657133542066453427196926956426153270786101302847207317439593348273721085520865502982,4437085405367838472092169283336,343619555180926900069804938295100516105,38944752108732571758101295780603663,15219946644126633295724647025977737344858911695613203184101064214859384959813346246941936441206544,38944752108731538506212998047082264,676071992525397254167491120403062937939370152078477438407569835873950957660392723477485060537322442582168960319465241,4660715593781087295934627337664347536928016151858161199220411608953711804473036433406915729792725657989436612829606160201,4660715593781087295934627337664347536928068027619427822131706040351197445599430203436599008882777232465488856954406283082,124681802908685379958576310246723855924075975852011658319052088450225260617811778432833684990242957140,1878274002845172221564238995779397099583158159249170009094737618714874522734863233863282435952,20563339771269161309761520585585154725876180860,27988463682609161494576246594097212411637110408727134214887227778596893644771857803140,27988463682609161494576246594097212411637110408727134214887227778596893644771857803148,1032592053138819282317577273600050249383285699375455373338358466220498994388993043207401170004778053380086,127962678995865865723971981932394417374908162718674737563508520583178767647260681622431342412731361272,15386820631307650839054245853465290579270140746789792225173196734329448806424424360504041461098493,329685946243657334632364850643929049087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 603777756149494579852894115801253258687284708834894744405411442404424793314261078833416288903830808372428992121155659304964407773400354272909506628241570811689988635230450806681983449070849177053012419807481751868754699336019867783552806310692432640548579838502704754333986207177872517167855167028325274295004751546684426898392302675671335360231501942222188122611837528938355159280496717543322479168871218658545085945324979988601962219596342946893345117524989551606272982738528014887938235773649461959539205536485569898885235174261485854421261282987181583393321694603929143187477063631037515861521945302916029124069159473855888243682815907825659363598041067650944257631577291506944228674719712178621912917697601198763866264902283573935903716952211882118194538515941922384241676128040252300971538029611037925766330381625423409114801733568629439786430622022298732126820851568528459772936706271213049091507606496278084174701886858038904351635288475853398522267500201761386278795469707205123467552262576892696094040890688079941821987259802524951623344324819788773123383441748803389723751557414787067452462112943875414893231449765617287833513279953953542318713661264317941020353276964459085093328987550237600121124294540507455870710872151630339479762504154941124234417540545120198180280331487619491554342756498691214299808200958944127800540341853540777807941690071504912138734596358522720248297502918956704566144742462980636329494147572482800589745075514590771207918494275144084891276351346867668407088447339178636155233142799314986404845510138525165586482331782611161858057864643136151945406991547756116831687531762214898966784575386042285948199458320161532690375432690608957759357112674125809303170444499338080684189317188783829477490776444294856836609479806641814004076976107618021101436418169013600528371429616788922972934832883200482257626355876487875282711114121712019521258951630071839488892690383713881404937979683511399711014590194213092841307884907803650267263038734244760111598305393496682231015796304060914597697365740639640871585088353194402241918158700204300694188369035664781891447179690050862967961770594479606141540332135471973895289597607268923229858465352170515840313500383810670675537335056143653375400483143243577648008580459858661179999441924737843693517735868294352991211388825711456208489085921837932155494089420088852199593854086226885513923760859958397627109289597645035360828070268667516492101787072300183724507286006829870196500604532614099741797824315696105204042811315685080775898616452424094019624755218949948874244492736532375506900107673360075829269051446376480743508022781872968284420709377903638902026041460612387562655129444887774467229093644797888797275540107347513363010735378679119701516569855686271901624236548728312352603652338251521905986866244631496662017312225130820175340551416270208616108572695687091231352040812499265481282101208593793881007067045525872732)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25962752021863252519119547878778976,2221512845718281976917255872349210439067795,180786690877116401986188154424785021305,41945825643711251258917244348606842,40242836263157024138059985339197819,25962722369331634455210688206875004,245256683492843125474923215834355018109,10142324025361441522929803233077632,5538277075787185123512037665683469942421281444751604859129305768262049031278572455163511961274146907277365546774819875201,3179077174009660196687355947394,2439314167963033696482458480210975667956099,895967623865973225473573294488091013306703880397938897237157575007957825096379592451491461078852879624581,1021393329427950632620657140951855538918266901288222545507162580450688005622337217383358976726727307405702,1021393329427950632620657140951855538918266901288222545506431829632022554163235374967000835216899341134215,34753566459996380427636555832741417969961038425321494710167955,269067353400717181673404604104592338509963198381730408747838718205373235859124525951527316,18418339518377480060926268461394326,138253991913213185178547718289151764888,489430664676032723351749027686986510651876921720007555700438287010686951664026,561516921119459500853787058390928952862620021421254656887784775620887188821005058022669428409785971155643814825601437,8511596051213531707768802212633223914165704919370148828117490867544380207956152940386004938893730,69726994888208894274166545014566312629158441177638318245226296793240203012224863593578915241891309988,69726994888208894274166545014676807970573758074836761006560446749556104848640646129892718388497721765,1039013189845401818891260225239025263849212837611072418831804739898879889180712001317162297766,1039013190391792271645585653543461052994913686844000720605179484429575010215974083638155389351,1075202158048254703960793183192840455837037934815350561488582323610924779349879361695937292847784587798952,8511596051213531707768802102137870980316906472485092409183256650189008913022557191523814892218793,69726994884134822321497572842692056301498246855728604688210736284479912667705514454779046914034870698,8403950132529846386863893049419306205021477124223889318316382085373606049082396770420095323177486716133026219,8511596055689562289326970826973402150438328299508166927958203148506611730557886063694988169030060,196739779833645886687998519554444143021,3683345481733777691362347279426399823814195336595338761996716997731781425835190703,8511596055689562289326970826973402150438328299510359180414199502883917257806960488224472067844529,379791034609791067768803239097609564107324636621991082648304527440082353539942854717273254268143407080184429014430076180522707380,126832664776050026057475977169350875936531712705218869345578557176005246633880474838215094,120541456823,20771178275072173885542370341333433,149835219634793190183779104630746866959008126642647002112633168138616761516927160624358184791165020603,8511596051213531707768802212633199230793876079150021365808771461116224165657066939796658292107709,10705512070007815350729940341621912132771162561,2373971310124390039708249346681830655830467,30506011848044368562120718799251908,27586265995265122251150074967632333,8511596055689562289316114656039754465223244925927039658002515652137746599322077619591920828393935,10741033854918517768612084730862527613207647232101650672084,94530543277086721780304392496574798368557556264516152904793930764599339861200991019000679158769865880435504576916249250164142827323469568173057897507288,1034831797881041902315717852939701361479270917892542741894290746997009332188094446381055492106774932203993,2786688623718897750590084598212096556398641615077896242883316568201657161835719136,273045939291995474810580244122548898098013716345801412676756335442225956804892875023624673,29856945022911246256150563133106658,30506011845625926320794537049237988,19960139378827648578792758921865703,159522126326467698709087526930568751593,24097879605147198275681685072292332,16771548883595121492341305623999032020314139119,2357306247030429951114795395570,2357312293725581489278889863669,8367254154673604700291108779301242477276722119130183961645870965207354506762031158071273514884618711717751286,19472489959962874831759593286707704,8511596058673926703666572718112951973937065681220895174120939360161016750271701057416007742040569,29856945022911246148009197032614395,107069505615490646057029528997785546517995098511407721356569087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5968711948458508429248135919006760740715167482744574345731615529846564407783424832354834900840949801767130613176648277895768957735666507962296483498978077150981419337536380391243019438072517960410214429419943195684910725607824316713856704845837705618203509185566460634517574148675452552914246999229083694232883622201993780007137632944874122127826915287866203198395902640183325649663609680363720544377306840372405295751284772178669744362414509297666015904468204319102290408015397213195192277787890302716593637405564285058815092922226941501394236688547704690608427090489354527686837247074945414693260894681872536368242729915445399790097415154793967153707957550887837926312202058028259384953782634621644114917945855813120692925425385761587376905523292685679454502620463236907345418291622558471214618224609816579024214783362681425378529615536625434652033503878317873242475821094461836321037544311457474432177113981873716196208759465937938174812582979657779508593507531189711631481453588011525056115536028485037315842039886419969831616436778103885933535951347971815173038554743556044182994879601719420178470460629489074066074219761386281766876060017167559794934520306722953387882258403490432829874287931977558127774700561108411427126124027797897245248082788724865474864053853413254961919362142756958308622633578069053712282330247463560259355241186666733189883091662955155450863077367152513933699375285551253057581466568456039346464785356372664928522766770545203928170692819791536628166471714064993018735813732897946237430654470757532636366249991267676378892997180940333146472799138348159452139373250163461741175240513393025503215621502377968424256724738578754632161071623488966720386195453444731201220521477778694425447038738656563128032073054488879926195474151301886011715467336763485531741002113132820823961756607255825245563557744121396288929079096780022414788128657626147762344832856247146742487086349335050517443915440856815073758635174929744063025482052032839239654643836748900696968744982626166255639000227921425081826046609648931195707696608520963957972444550868007396021462019576215353614609891303381159444763518102982754797435109875737028457552853244579719860059453861863591732302178322005080742189630179795328034603400234052377629497817787791778337054644952394878250538213788154660221458869140269740837394418314373773669752395838688822724298037670306714706626849020179183490341409745633994400622302257928279449057384846769871674428894238248127666235461664663550349500265201679226335126737873157213977094362320470753700613033723113952986165790124096925909580457291866140309851242541604501721341582791157363899860999588850938977997969996688960870423795204347331356737242964689205767903011390589845500547902016340708385844258708049871125232049701629870065757687533967869389168231817046934608935141528686647133981385855118064093549580893185297230832243837429150342841046818276143197210705702552764471404704529924522992931919638671248114880827412688156608173196428340149850789159947968379041773232131447017897197284851773819386593625389039396)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [285803330275256584802972368094842268160,30506011845625926320794537317673473,1039013189845401819795996350356979716960387350338172946438059815872647937117658455946656066054,70000534789110081849263741901152097966021999589783575931613687017487653595745481272473041942626806288,74707121772288536017183161438839073725645756742963919573278512894917188336654497855014558004079140915100816353814,18824324472458768444223765541562907,20690415105598511721221198631250460,126832664776050026057475977168547210754972986733674018430988500635168641938381438919485982,18724300374934376399653978187432505323876824362104140129502194001356608140274639476866196004317730,1039013189845401802606561843377151998190394732992957152420821075977177576374054402360339769893,135891462873202792283669917085093146980544092190233158473444840243071553668633197117344973038437902898,131243588474137588948081532606136131222171071421379369092278769807381732211536412079872929497939552819,3733735970368301969457898138174,170161873746807304459255694329128430195,4068701554715565961757007849662491316663840867149665070397187775441682542957603445,5538217972777890520593948423118807952006820273716985749393402143877824245026040619328264560074698598799021129124280380024,204326633331918551306880023300617695589785238067246219280459414102155507672870998418008783587252768040927609920356444047871238223525916551858,3149775534528224662850532180506365944426327247256067042902896450623317724454365897,142244597072609840713368272935763847903,16020945858659373650888858297940083629685830424822170196528487525803045997014235392817445782793117,7716754820065617141827287383943127901741296573,520872246809368453492325991097424136347432607222803400,571203542124207261894154550912582517371211543076805797824028532151811581930527577204381178958830203153365,3031204435149212878736795491857469526784578782958451105326491884599214679703071703,131243588474137588948081535320013128329044368230857596565368997397914107172960103154293253346770922476,571203541990708072148126195490982984505761989233218738432447023975263253823297910262301716851904187837431,27259962848025286331211809529262718890913107654175233685471127538628994029632066333689,16308968922016738675794120237132794,16020941782596671019784269369151606449907925488923039703305287901175964256684742337944643015126011,568935009006480382804519938679232297155573331038862215367847242558651754279971798733496647317586822491073956332809212,8511596051213531566952049995234953041170801414665523891093603378873640171260505697354112902999037,44461240662437147047417496931347454,1039013189723807133859790671244102733209998311191725319756665578321007237116518273431912229887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16454880978333656724105955112722278966701005294094779703668377766717261926039465677454412835087494002620952806838289246515380220181199837411111734381392317483527091489681364269546669653896592396852271385753315309859113863142055008677477174137447341508464376076760742448962971274962499140472392915648108128463230088454407553814348140099850981550354285666034130625105614622952794152661993674797043038431926793852748954759773514183218355075465589569207787863366455351831532855893926613904057022758993613221312829429868396123772263050354985203902398592997904259357073508579542304344058347269120414230309126988892264388429046383704694740624895102698348144556290372242472403483865349674222229084951321608722126625040213315873509002575679571377955339141293346868900485579500247282053274940617954971118467957538071538219664463974805614267425525322964343508561616137327159741234708922191551345993047795102429975750462240645900984304040021348861285562090730256097210246604568743810528534985807534829212600003262304191843208269297507701492457882168144709481651960373145245491298961276844160176386535934671707682136497798193690217310940885448529333781587724877456281175853799241615729685988491795233386057479141550853707784422587222821532043236707304024506381528362379949536549840287607609353207604220312827473327711001186845836804190808926180417543403578744348804950377136492014744732335094546440353345429216053155146259174526883098463145569329159156429510796734922314017148616945920584121106538097098119212581191307451279502104265071673179156828556989072812075775414697822618967270336279280429649375771489459694046448037309314965425855120632683754896972545346435247213171511084495643332721338835917178658227945969418563214208579055034845274530519719100607036628927987859496760255292604191849108654142372702123371865557897400314134438180098489101209317077644989516405190325600717814502167049663117617045837540518032543988215267194110655638492176519219186674587259690545795275860941308633941834493416211470105460311654186257030332870877190044342846614856072484605104678173546820735802298946684671129420594230089774981438902769001349891335036010350474797884705977774545396863984287099672597389774946358486569873040693468961861963262439415953596411817120197033512444666773665868609775232157733294174887425441237802660682459923330780616184052229502859655870593363057316773656780578143640675205946889114027605063723844482882269955666224406221308718880957354673053488184413165373661108668755069330836566983987695730179403670332505755891707519413072656030623881361015760442280754301924304230068728511701013199419753136730483540275061502921590415584863770803886290908409210374892302944620997344638581331399389263885063481488064156073912281561812690230596235532996481017314285127954837711652088620549160532611014737449647447875917685327053353865289732300948408523841287378388119307596003623889094261061124227446283145367871664264304118319065502464622144951714058911405846533570693215483613743803561753394810778)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [913885581803387506538218463446470069937414575552309667282163367076714768126053503987117568472349850479619,135618089923703613646796059503105494568914437992507446019271142524003725254953192497696206924716026884,573444380992389790509168573655143164414996036146192228599289520554976997239182798889983933991536954551302,131516994814735465742184936608315777572568054952326194569749902777248022341298659600205873058718788617,573444380992426459643480371144087989037305578518171144261613245549897650069101831329979608530416155339786,126832664798284822614446920240993456551245435288684824851747240715282891795542511736597517,1889953982473165173597743797099135783893832931503816806504547498028189986837670929,126322240952275622841274145636915004241579733850222172575528656487691745456599918406657924557162261522,16714508108865358656111707921329172,5709606073129982281463646862395991272282238010,2613538739826554207912102168471311239031867,20717166313530876507555146539592035508028444998700873900888820866659483231076408593295379316654783478790950617486940063852776602166471744,37970849813664483375029323817430083,4842287456421960085987652967444324009988411607309301286311372472153022009930068492424949108253702265587131830375060450372,152301517040940807373353174609208092025499686003542334777662851115587052695014691511845501087598619720,170160332283670170573570779131881925707,10074257693060907122613887544919157627229999341368399886091443935430240558823028074232289823384791100917132451,467728372034412142299383083891574059357408842347590411868089913249254212742318,8511596051213531566952049995234953041170801414665523891093603380496272583857041953804419145510075,368199766198188540139103931308281967368730426537520319,8367254154673804957225859502233705612497081435449164945808955739829499908240924744903277691034460508014095553,140908309877202263239162749585537903810,150108592584285406841629918290567698328454133599569509657533840479929458090676330334553048114849230026,30831451430300949431451824498289922,1955681369945882692844538332441012124841757680293336392811132581913699565019420692313358314756,84332146509036678598930978221169138984156712993921150954296790115635736408350731677186224427887729304306593148181,131516961423632292222240380611092119878730573694785913393011500276160325146029213029048071172915309849,343771901384999769299078515254575351654536973762744921686374300435644464344346,37484121499568750956658012177542427,8511596051710976398031488807538346291329534285205870340384678494322319212275608250511397307723038,117294695086869232311560892440361669062061644164389,676051998630113588939690969618995111321545049097813602025962255488788612469911938428571262209974591621215007486881062,571203541823825924885563457526765645292998193940659862656050470162151057195984035288754299968290186964264,244591987909753951450911032740913130793,82523071487756025077162573811663955480810398212131307487609365925054981905553103089073194366681811402456209403178,21073691100041134084459270868276351656532831036945689986749756270428236020500442949409108762190267034269139373266147838373164,271180767299594967885407210979319360813,117293223019910732184381796217666808562199839223095,131516961423629805484574816098336584177273779968776559731967378838053869149063883575714496132272991547,2941594590952405942802891418942,4660715593781087295934627337664347536928016151858160970047697286055013577423959305348695418310413552348283125486976085327,16714428880702844391774112766700881,3179279078495198955583523269972,61753935667477998481202805025077055424358461298871134107050084555030212129379297984665936239378600035239769488041938758940681967819922888105271112254861971799780702,571203541823825934833242413070213822651907429966426812883204822908721991007105575129141193604701307907449,4679299420362381976600488488464973515924065056115042179349523686662489537296927092712772295092470709926079890,34753566451015454338299705280384218325565658764303644598840727,131516961423629805484574816098115620432997249694460419541555658335342163986264164437009775188460547480,69726994851541251749990133869680877063755969288281290918826963649178320451145663744713085749813161372,26044713632156326664020482336894386,25714098593343595770037323355778068240514881690846300298128824,29938936276057447385418354583809497,314022468416377922783933694575997004673051433534680309391619856977256747854056725869026937952821680361142913884859882,2941454345225658593522458635756,4961156798635983974610833120740165556819539597592972402182073623293432,3950374712005378562560929798876481222928931991520113680186015990040636926585843199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2128809857714266233420720803874233476781918590468368270631088751150718969151172017629745675294356896541087203100460508044588115926300453951654996875750178466008606250018645171858135141525740177291533869149167775891892424504685661499614492682559753780858699418960446846667850515443673481391438575799715478054121230387921088067255837209903457096265217247343544307722343120002693975669688468538836938524948290231962950669846131478100129125909105745427059369575842454983255062456222535839787810534658335685582314084678130067711262447993671287882840252784525665998107469108162014571428376935553838090165223098298412868814085444227360693054047819463320591428970639296013076846612834940332832805118038897160687086526622315824505597842179333350774212582532124536411845294767113893607654768190078600769201031823652532526982353856006792753713990673665474444095169527458025394813874690917279987486120660260028605520965682467089315325358185832449708924967032747283356522496378482943975696372417610409598192812551759833959817211867351219599034290463189619056565433185559777844938013376447948132136628944035003270308821764070167534743610604031424628096084131551155927503381106928612976673890806202191892396763845242373831832136273692348950597778331297687009794611818099409380852629030522030640094098968049667663898023239418138826309112062834331980189126949794441970591342639306032629672792066021530797332158744362526693327962612380662325035902800723224557991887621570422198404663221318692074982821368970390774704261673975420649940200887597554531950571519064608233713173218113836265918939445651115226128343806108331370830820396426589259266542815232731991910851309688187652568520081443421443836536006224308294711414895740997368041638288759798682895453563854547738834171684588177772860041480455949786789807153723499396804806960255421117098033743617490810266512366391287163113431983070049422413557002830663198728618570165302696835688667295647937662811910157873772640776286464116974259059197966991057258370397336463460807726141955060426031431149535165009778873803168870142594171045773802506082109077433468910818507982188621034594140618547894335873900506546656143377963212276300220926094792656991659364325738311698639888518559022006945997816976158606620217931407773818426438277904567829970631095490532116524065657883588689510872226015647336642515308735288686607825685360928839333979716580824590519829082232960668560092583090597818531784217097333712471106877636259981347024070914049508438152937988377108362516157565757582491198093216840234946572226217559562317870814402612419612216946011637261460274936537662962070787511417174162617002239831759032984090370874047740723375852071483364232559475945429133235950002405099966219046560342994161898476169610871131120464051014959959654405056273668771915905225157652300596921645315468532158169804456649663714767065409059976494907619911921137169377456947644831498397126788703832047167728449607956373012026224694906972506421214916437869671314326537177747963682669534068163049297303153007475028714903834408)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8511596051213531707762467734352531442902108484386096278358243729849056595507333406792124949704200,117293223019939310667490138593108784160217434795619,38332820804573446119774966233797404973103836337707888120764769297045501610110897318893317176058811738274536730323,33270094733347862554418242331446392084047311923826435678770627932239926192543689518816,29856945022911246148011396324306741,1039013189845401802606340987492405579637907225257932184126635961301926137201772548605874384709,314022468416377922783933694581468045977847371941638794305652232806021690653981459438041783621202967725698258869268348,69726994851541250596382257998872759435180443596271955890631160904477777649773907520192455198520749958,2814896167119224824996047336842668316635015,591091422787494947606922533323345116564211909212561775075430461546316126234845491954533380049642474633368267739213709,9119521700718348156096970506048467023157242024218291548566397070078467246073937916014205418053488128360034192,8511596051213531707773326003700194070799923680636157760501875263716186606736652002003508078423953,2814898825899734948486219871248740990922642,70000534789114558061948287493174803349279863084575133826118500724971719567751997430236638580618407827,8544987156874335700921421813050810021971187617307299158379445937464255887039804624472166906310556,571203541823825924886656386647959317583005452486470634374598035411760752799143130867703060033714486620061,170160738040829984087686595748960677791,573444380992426459643480371133230272004601865934878185072783416809415758237642076050738019187852738408353,1229689590450466052846632290638140719672852942796663639597746292003307603869886397443852862636110811082658,1227499879202214637951010948975469440144783181793644841949652088935550791216110777331215602855034010120100,8511596057678855234948926525416871394594180379037296881057097878040523672562634489133171902361512,8807605888943998811847446149647662180459359923653697199234345029786156321940441840791156920530104680385195949,8511596057678855234948926525416873039696954122382885579414119856870550358147544956317278534741970,69726994904505182084701607001724306399799419985839335799396731346853493381543819512927117473468231663,69726994904505182084701606096214943058064629479921979054080810410304544085442423599628270739197636605,2047298244119702307893821817736609302065151]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5441504631402487014132582345694886612032007285427203456606044446123223826508113621591398821387554324121833305754986515163321134023458753259287210267145449238722558735085125482590320253511572847220673871682481070527377822511971054455155794624436843519203499058625842911762121962131381749339203872822862097578265699622476953607931695071582932183862960532622467131527621053810401075762981147663022327348248995255892720064471794770224092742593357789984766442234151035393519937239069930523105042079978907095357889988047200409982459968129173701821157698863294995658277168982921802028194640705905301756293549888828142115216345622792294583856506532180075216991625369344632735151009341855108364605903466533613027748574634893439106301446021043522950098566014952092214730832666786846491453881501179793016559291952716660288162113446788926407656061591099581160460236798507323701160098973290905835258218210366061373925680456010532198162866561219293796334244659284861534969720161621981576307570868869371727108766438946358282104285966651138533447615118351788148632533688588443145714318456849237600613980945748200193916227372993406581163091148913204526844452192410508518692891928881830295692846465249318609797546133777738843921310928317032663828331460368010158863045403493000364857994205589052322362041624788678835661867655475626013859032609828388648399105648827297351750119028177011800589854046121150138443666693247597365413663259695059169787093892591422078367797430414370738725007504772648909934677627991054604829196170887283275959579452084648267998414539009093773166848788948703871722087904523510387733029995921301266006527345803499037843616326412582391772144219533451273439880594315251972094510798868123315734061704430084142845531619265155525048210108044816939279026996503676550173572167783437607763226065527486391059291750261027582127509648572241358413313523860202540037780781069342475918310873968333879662938148197584152206001239498094044809441676027471709417908323824417830958664846525248023515209928087426294436562113367795319363420386824752237660104824307112735746349266422501726764666784225200696503255207698351595249979471205283738557445297202518162137522627320831804598613405879832601303587409058467525517045230867447953848900661049620186519083511950581172203883022442215377536000784101401204244563111474089207527290800986830144468965816171039059470271088879175838138621875511785868762666306814721546678601065343109140483485261267750352458930324676441114525964454842857358238695125384155907060137877894027986635887902081405856830910361791554051922574542755949069339712954422608249830047543674438864661382003413985167902400003206801779516001593283175066422400423066881676663515176176993291251804536258210961892011909994126903286511820394946473406845991312562772961692974699353087378800853245175404353010039125937259709431397254789606472243264941672987589370040)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1955681369945882692843765336850171581697564987636761365960458057708816481725242489600292794372,3016268536164266604342102009509224348615480805237666951217,276204969003915583787403059644495754623645382136049924857358712269962398757944508662688084639724360312152297873031418371561861321,126832664872390854879452683410299765561034324597993871484320905555762692847254264709492997,291120890849837898483296107060090581254,184602864468277054467440529796967769142495316655914122521565186803972123515900507650719182165152404512465735331771764900700849804696847757586,296512608365175415989126898126330353193642362996854427260768103339385356705022442370480562202414930643054817448895623953326911764,4199383994044162475220502622487,135618056532604915489566496794460096897310919191185082303007325035419311673344788312821027235612963096,6277865072220505758905417839110473717722098254940214866203,6277865072220505758910734751093613381213713483181336506655,74709341890151366440184943325229906927803351118207292569158027651438311369530110349348061193940219832479340671268,1039013190148958660116044114767313014960796622596967978371700087289283590955794420455396454708,170160738040829984087812696571548315964,1021393329427950632620657140959092544495599163502195732070205574691517379663939752635825075727221878010173,34482532821928215980147377679577407,951961242420438702093376430261471545139031627954690447100012087347078172503497675151764063847513168392517,38332820835931787055616951614311519032291160249160831315190599469427150930504809467571774822034383027043462918502,4697656369089657163851108955375517585716514394639330919447688207424998914688976618720765242201373844145549728,10275445003177844856583979878559989463834676640529574148902822642589522281204656529718516886613297991476425121,69726994871912606463349828715919879446674063699640174871333471018346629795745019330593706981185401262,716788044491748888628977912039899606168125455537330603846099103350290823863335117858578307084745961484749,5871927660476406895648587055430857573729283731761812306707243854645582429088441384541141771933448688174739931,1039013190695334286054530415966703488838575856669592611201274144319537367224388035523461100004,1889953984019264229625513471410738873750126966176158663223015127657612111250731497,170160332283670170573570653771986645482,314022468196213254920011207156525744028771436194676214720488634956501623860617823139174882926781979151152434552877556,573444380992426459643480371133230272004611739364177323685948417951310270381141095025552084068133660373503]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 34590883595082675883735219062962704556048032619725655179128661953937736749161007906073005246869304952874655820996730912153475003754042758535473817166284141069064692118415406045701070432571532591101070302712933543484362107459940331052468271735561278039204325559379599232518891104384096418045663350452285286578785852864971240222053886513406502741406887279317620527077272080633964819977291228213888457544644874640227525715872236487490510432851440632192363804996556964764187913372113592866856071735330787981497672550531906561338851070467291556172137333742966124734306507842688838546466375284158881858037598180756653620446264070443398825204349624930582526474362434568194204441929273583494671171809869844905321270600026153681898523245077599933530412989032274440108109503657537797782117503822737693661072327759150100448855167031852615637440875864308180285198393788063580022639768657309644057352438906106775299928384541501907452606443412390755456729298448896358023546084728127626849689073490132651408677681175071034287640662223959296429356715420825724601531963583952295103461928507737415096309729217556900168542283698083677265010107206548301240499010169905075596760552494764970739452181202635746037812555410354719059047897042243016511150583194991601917358358257012038226955217706776326562513352450163952627336897242736557037642984807010566560560885637636690667792224874229796231733227450996005075255305188762955907268248759337319243964391717284167581581127202446807127443397169440851400322322355156826734595834196966077434174316059786393130010752002804071993183630530915800222627644788379567406412117018203655485570596980687416633859467392010127450017217941060823127016284879865384419197550213276001508235136445891415900718779495718923799563926643549507054655032001122338844664913353114901170635590216214378400578710782550806379454663180953600715428146611329645916071651459323277321031147121979550137552690792433516708832106470627693282759480135651445448767352669942477324485839866507564890760651014184226818124033656081884590105571819957987555292333387887287896849348034258585024482933812761804751205390650390262060964173054437828947097358811695453260710157808299572514483892734927644861745234933214992967048799349595603699730630319880144607141370903509082620762745663701735682272649469232002099340157954801098214321679314058995628314826805325681368629853875759499373714422621503688351197290231167558595416692239615195388578167102337206266240722918507138110043325973551140087285713043566793570763445110161823673035216066326827499291572763401338009568866096393673957170978073491564408308168929932184942966627578500219238218087845380065153613792445918129603375787086235096421554585563782539041315369646048301140960646010363485613514173368229615843299783257894240834232153912440474684558636256880859316277139298670824173093824430600659075706610336874342263840861960)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [716788044491805926632418900360170920833361439889468428604013163193936522701696233209150560678906815427276,10073617124970217904929062323645685734641728622020192627555704982532421158372101569398692513077627717296075532,3031204435149212850761811823984645104581391824244373602595911707023026367520748302,8511596058176178471368666258907777654091690447867363761951181856597712880105492861884956479173392,8511596051213531707762467513388800331412678121265029850299437941966495994685473417961396297118512,36195386763327077147110217056436810692583235541032949197693689247949710808457318862811997727552743928666242728133892027560812,2528971273646548310113125151914038114311168745366529073279658443265466825502120430364431795025231065166538756624096173011681612510077,82526759442496078066707218672088830805140511669146106138859818082361479999988309741347565825788290343600482530208,126832664776050024732071065950435093728245532002815521629028495519384737298099829989290919,1113222863857220233898070302753562856458256467758260420529317405373255571019404952148280096389991413953455,69726994908579254037370578268751901838042870941887516036551386474629431247892898812978675019327583154,126832664776050024732071069245059868037036050320449971506932308987051829719220899073340348,4242330826678562092792978377821471402606712368978274137022,75731197666531596055260333866280683519670032106251946599494604,4679299414620781976662535904804720516850040604003847291652346084025739519043135815132351477505201827051844597,3623407536186096479030287573662058364100398973319471534307594277031901143939068316303754817835183079020690910613045377608835467455662473290465965041155092966910094295020543]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16162968846714248379797472114607792668413887439742642419014128714133689985277922929121869112520945939234682628736633301624862383109917201884683898353287348090283978878188902859604328267744567229607771930069354455071167511822304663880348890782079842777339871359973635346557115943310225789670211847579727450651210764717738315222252618190719990481146193388204427602646470700613588262615421274054868062218406600870687507322809203390407406503231307129032916403127386801230774914128538057817919802318524482954929837452931281172606846272121432506108941387251725335248311560234577007598309512801046170787560886108573713260068966502461512757615117232011183186834208239157375337118715410836028459533386764462258212616568402378721745231375220116623469704665586524542075831657322851923087268420031117906673306129290858268918817796020689391472160830398346106376728752429123726743505141069654423920615531804933608114016436274732120744734671465716171632978389632365301505682017960739806694078184971425020423732308431294414678918457919931086901775844771786901594535131917289808152728031779034493170181024497042244541043807084477404339673944250251787723403753316453568878304068830219021068232334714226095526330601234887703442348367053242819972399599037733326242405484296306330193048893680157869299886129153441117607371593567714993387371925285111869759356491392677635980549205009625733617169795468907628801162453085658820081353366264560569321129514786558316584536958564217618283929720864214694329227517516507122942498271059567616259899108471587824175118347041349417619253138172421848713606693073490696646017808156017023476448202224088926469299157650596947988504287184849479333244377801545943339272221797220740027566919438249372441410845646633425932592769880731564512444594079916188170456146453616299838576044064321982671720936199085873491420028198068704963322750627079006679851922476763756633853233877387346985014719295858247308872394973317850476646986821317979096604212914957218104130734232776785757073333184368004693594164649587138038943276473761742810584099006295325194145311076748149562643658031390409912161565379933849884350016640377724734661149420643808626332292469442355496214108552556234425378603021609608760982069375705101088836496323504554372059190848466697671987507891719891388541536758193101937748916797735152121396520019503663666658885498312924465399477188705115041379493512238214858668401889117283692941751510040001590689523845220583323959379342604600230609993479976125543476232419750076095091306331074272377827436888870962856888478943861031796745440540834611944824004073257024840882194710113878963942971037333004417964447537221632728881168161679620182640387471874208682030866516278173492948715473745277263333926685461615867121997661884467172841435432759073162870406281800931089702508853867524751113084210452)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2221506862812869276927853693767829039101097,15482503024420169034676643792777721397623574227154259053705008336377613664747866141941,150108592584285406841629918290567725306504163071404780120744673077369824587741032058780529416283993339,1747827161026359502094195381435814470268160,1104537906381506617713100182263364248012994331827320176,18418567331989838239479334831404529,2572472059012367063985565817963114449571190326323109897071456828101673381532809826752764505133230360619247384922865907199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 77086646694795644987660496534023175927803982385487777426108523853094560914739032880818091710265522341572614360061144571036712382010294301524496938594829061048587732356870717104060059961560744275453953372971077039060661864572251903894875084286573914491917556689678972916356875575672266714995009764169062668755279965080283097475103430501418083868940300793766957427922881571512232451369078938065477270272289499616450594479814529984265186991705372135687946456616315060152464039987903900426106173693355331883403648367469998718203407577268668078746900554318519041796147623801634075359969165581743664298221491280365610214965865482250461868375041493389912648598609441635033197115948992713636361585966388796042469404142607706979219876732926874317842044451455124139684794231426968022138980371376248157366814658405488505441483070229121975958902904336054201343431997722244413829018750669387602479957956773629963579750700398751754280301008108584848585094067577207895681018710047850118554876447930644181733496173504673109967940051179884050794408453264599398112492728564148211726317794884566617930341290298121595350047630685203735245754619118366871881482500913072923968035585431702991160734824141546041547036890920892313191051734014200198259459298367965204854731543668460146813184172970855491636960427741731862676984754329889281222492190569622253585239836075352364065548053058426967419186383318374357581166368364126742312796104637152239720622558775039282402776840442818342609035646595675487966210061968890234396847363782018269031490941158885879654189429498939751595374891908535202504274916772314264940516137165647670181151526894809846718770032107739970314951142298972221545963680186056981327348199583690561443095779419563479745448324213539321619764940180535959165484472735214592807326686721611154876757516843043856899622868188535805610962106608689053195907587037913391729943215691876409692865109428455688722135418531679713006849666466947021343516217903476243764134523464557004567555984730584659172252016099075536628910036487830262924308410537018518087201634776707912200366483225145651127297711975077028058346771592634129760440598855040042764419404450196139014294035153126570601838129404868350485810210299298375591135738333572111329499254738486353220861805954729103236530768386616395819567284753323004123461484555822154148063903181230014709057851616793432895643535690075354670401710200604342485435038753760631174046714061476874667968415193070002964665725367492063862234092009734978588775903986097748158279177376744689469677662065240014094015338338489145093828550622785113301124570948747992500463061696099362216441062106991351632556547982118263886502352672661400127349186022300695666933580939816345738682578660523909804575821020735088430794640271419331804117633234728485702448)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1229689590450486424202499161872553067193919526935012802733114648459072637960209866350292501699088886118055,314022468122810099937504942795188927170006713254980567782659058998178757298332914438842664794605164539414465348744914,561516921119437101492253848885883800065640398885440032097292678539919177115754390909034803702957449590805589131376420,2351481151786717768655317691952506166407520172855512016076177152541686675568238325888646211293454469852678213277020595154690943072100,126832664776050024732071065951640346328235480597198663252664642032599990489913742007056248,1075164974785933392758078761703131561731034585364409545387836321569435735481365528928711052078682273331071,571203541823825934833242413070213822651907429966426812883204822935944580360780658250840260272388638357430,36348603679460730022602242689382339,169494825671564086147324213491562198981,1039013189845401802605347136021762363226864324144015894739497857588081558666446382433321465845,169491417979154202329005733755106047992,126832664776050024732071065953046417116962097088297880083463159309806918109473685737945083,760303056952484086616549057244729888592747300311949309412987746301,140914881526516225318308131789267154943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 523069551436667894017413318472860889291260597551556150512125056809710006136140415336817123979887936276042998013206483927615912812838008891458836509451500520230027582270557827642900268443088096873755321845239858586666714720610010304642849877506099737001267161590671954124928527565163613988805857022497201506925641153607243848253010456665954944750106765601599355664278475063021366270603034321562686461648620669697713070304095162722600789300838037081110420816989395338619194857155591039699681623884687538838390415939671490097173367014337081384659391008427117642422484414638244547904187045615430283033214396908979541855773503950096099513966793099623585365062099288990477379157381624003336710282715470109315062043189484422326496174505736189783118597360568329436748352449308240902268526753635094597303910746028504936129968635798066690885445781793603878335676815365856897438230607740136909763628385986347970963665462511510431521808371215205974524079210644475796052719040216125651003610826560642428382567053516554585656305990385242617642123386165458508276080316971062814648297245709200734002063145519177109604954986327212425710326605656315511278869578578950755262194918242590001655927595959403718106491648699924133289645455253337958925716610098019341113268436581782452309870007070702240866046241559642796808964233077112995359915528543630262836643850763628606122663706882195517599991342276190213117164976032194826400589317213629427096609438688040499016263800450884888191630889209115509094520194836657091915956771410823917683711122374434229203257305603925090430729964764721741051601145468388530804156652392521868197669140071761760759155568186426941742250919181209671225937410192929353384217672489124971173665556855910145542209221401208587317736831283655401907018280865966087263592154313978569339696733608941898826197047943463048231839463274766223395479885491720448379409938146322451976366564762693983595393941451850061622892429440700856656063436005454393111773166747280251234736886478873179322906067192881934732010699075286650153734195809959627600309125229360995494174163403303257407661927195339868893990767863698266644061456564600446887144783385406051141809917651745106456572655477950531340090488287605687190708105526678912814732540114272910130737008587317334404204613400918903452025361546323415562563071016281229409427638370294987418511208811573394684535757421728551895357549203908374904661681208006982868858341138735347175732731838768147254102485335554413450550986803374944581867970284257462312170562590188868709936916173418030070954890087889709588586686984935812922475020403975717712356859652653038217729756316490902722900196366002923107382265500348754318271783190432120798703596697388120716832483211088602053908558594396392967407005289843768676918951045408103488767262663417894779176124163270807655560321884495684)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [136926061724209164176963477847140776109,126832664776050024732098039064754362604066970265352086480654062942692760621707941659130127,69726994871912606463461013550236629246406710415455883195056012066906897947136866551404375234470918427,4600154710257228967946885999939150641336063826429490426048719869314728787346307098991851588475056096933613274419775519004,314022468122810099937504942795189109361926982780004890538675084363271809028063356697451412408192297185739151683729718,140912285378086957904493866536270248316,126832664776050024732071065950435093689332320068847681526103434383572545718394283146459615,314022468416377922783933694581468106745540328249254221540998830678835232225822890971712088239338500872664808832481760,16714607144068501486533702535625186,131243555083031928993954146382614035410421054543762856063216097683138649951022544075734150270479874557,169494825423966406145821478526198757887]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 14753006483165541751188961684511937277145031269781424753167342600757778648984940140729601554381834625343857895962568386762468542143665990658698694708707286213235369747972500834803972324193412478172110826047063949324820269183820599521988038311935586229029383185103340067154570218274798749461405263803258521924790441846850895523423331932218925969032966663097346818543266206392172833080951026660996638859073620899773349671968191570840344832970670743980161200203959073002002857859763352914568098795171012891352162987753454272828003616812965510495553235515708190868711209802423131211196297736461053889965042455606620930504585737558994871927759879859546403777187157787437557378262163206226353804243249141055492832646015636331875805925885016083085555952298035172810188088812712301702513878931875057193438053530691799175482162441801791105715910880292689188072955907718381722180294476111800675290616103056118992268636345999697116020052384609989064169735840235468148765843458194173621986858099351679399727543749968090967217963516066798597735577025166691056651331367695508162225446241250898595241396047240755015196805229489487959856174185785376678677955523098965886929356317200628732870123733301680940249797309357372819261257653805636267096642587763479398385233764766766040423740481026887700386944993976372526620325039966836483594967548021950861132806576195093240497544035779540076778636150088645993545203879848074204812762359986205052523837103100196169909665746376828597353254529750690357631064702962769981597061060280856755028804299006395697358666052090286537984951351133922311322711755368851147082335736540719859626391090276869036885939570562981823879668246487459442206004055007649626321314512946025104795176405537641447959755679908321520060469560017779373478649899315265775450161306177707797254783773545627591680486297157129842952066025305695532598489196400647585244046481365412424769587756789051675525494051321223582350308556053327054133047266015654637820921266295394668296310184615667842519782463113535518547554987156820583791719440099627754886736068104476110857709357249549509980429273450828227769811336265240866865566232526429498769848820000606784811823094970872390419968980804506399706917187157706872602663372698304946807108348165190339049897736393860738141002076249696239155413930642073517039338744253277993657364841121630169879904918182642785952389126860941178162397700804072534499075394925959427194082439916763291989955273029147357870993241948663569134635165263113662599605953625706584350692009454201365270029072472961147650563086491647518999951150254189947466972674183379595539483663200642257314274179313132507819850122825286582745040995860259589844664142052950237194049274494131310224289997682558076228153597799006911964969974971150425525004707635801196463258440037384794307167134544660666792125442028)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15482503024420169034676643792777721397623574227154257998791923139574142191506750028439,314022468122810099937237915893713882072038144196012009868003581249739997197991327107545285788653325407638586682096420,4679299414620781976662535844059268689589704263322343085676101751113442922296635196765566284702293538499574593,238730635979722008403685588532633183402193195478720959217535111925686300576536899138730840,1955681369945882692842439931938953469703137905278446282628700574740591380185753399651947625405,1955681369945882692844538332441012124719152044501976818107774455082939485390470218301260807107,16020941782596671019765267922443906823807909545643832005582121874770484363886707148474369127332834,131243555083031928993917074820660484700636202925831666086019472115574660868575888261077394292717239295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 26028152173750944035859848674307865052313418668756673570375540624846466284708489844737430064877243719895097393644003434116126576266778829371683249457542370538513903359714299004935544055616122476542021305690935333226075357822410245047708486814577073249676888018731425746608311011791120268151140007321100955423360075361406734285440415157030964915647282241984738215444893705693700711276742768268471024888108170533854763796465287451506647954920865822769055949060334503601717478701726708254707156413886810258448441286564438633474030168175669839089832849108375657348585267029366765191435354332294161924851762559567513214034295026606687171229797706406690529290125902305604601520227940848457355090469988539196511045595210825851518739903349949831210420642816550632679815540140778109440920368457062741864410790862023067526452588692973167452194761003910661552149412222632899433332189950374229963023013590517757614917358875351372545798360054520099201432734435029134939516137466577741732933389151052817205805089913508307662217278785403782733793180267298219522757021513361699612415602079551914335546567490741073991468995383699385869853091575183504421391690537071409693240860463269843664220617271157630731910961842588514544912065681187313006972157986052416697586281576710266083390180228007334672256328501417890165657229603214171808123670369262850554450667070681608999330836644055474726093250506877538653849965100616516085236051598807661169418108535004897656220804208245503212507614733615898344493866350769627838964738304838379859970896459138298768596865505798362648606737410309218637567010730664653783836682291697469603513136767835619830448273772090570693353050007939878517241168571545409547201900807985148272053592095510573797803974348830269473399506942611816221262199923272288783533776013905681883904701425924403879549205498135395492716237290723871832143572706529002183972068625508278636331101654591025098512567349367846118191464629195860483613557636359474384784525302223857071095228891817664044388795601324313038646317701212606786181227324169040473827486211615724499768305232679673928160470880004830955645148350449104074447551594688639238603332693452645988248551968404928445951225535516335222469277711782153400878945482919733109224028454066590889895038249726119168952681002206726351220101858090539305161124148008386684467074167665164646853421932356047161700082736118038363368989625750845650889215092148273589041238881796692210919747537590622509155897744289293209287973442351093509373545223315346430608203609602619884715417545469736446939588684965397690191442023326803490560982316809645286247918138651687554285493243010287065322786192328910432512363373516053616272222770642187328909223727591404342442268581790012706189766671968735877783306866566523951682951465853829026161472703792)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889953982473165165365801244235561694045846463275666259618154680123796654236220517]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 102 s22 15360 (Replay.Compact.unpack 102 15360 16251153214459327733522126332659815681280645734136110586454645624011158841988944486567271035766671690614145991592089390035552170685512892418166838384726595398193387765854991794578026590919675325862670228489992679936060803428133959288664835476045983115980900444519101802981989586574470555569610921245058137784790802565124042803687536801749170344376588646587616724458345126180105254924107112115823955787353772119665762955667673021321126601334111973113888217368525341626981172259350986066528986667779490042149060014318752525438620871033725147673976355483381)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923698704157649214276387704129918298025280139472569886627439312904 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15461
  rw [show get s23 15461 = 61514547676923698704157649214276387704129918298025280139472569886627439312904 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923698704157649214276387704129918298025280139472569886627439312904)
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
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923698704157649214276387704129918298025280139472569886627439312904 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923698704157649214276387704129918298025280139472569886627439312904 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b90,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
