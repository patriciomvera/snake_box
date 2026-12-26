import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 57729259741193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 44531361898509) (leaf 18143082831881)))) (.fork (.fork (leaf 44531361898505) (leaf 44532435656713)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4276503)) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 84114317434889)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 100609542250535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4358457)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 69823216672799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216607263) (leaf 70927023349823)) (.fork (leaf 35738356228129) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4260167)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 841863304062557165278745624596) (leaf 53332555800661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4325725) (.fork (leaf 4391261) (leaf 53332690034775)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 70927023611999) (leaf 53332689952801)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 69826572574827) (leaf 69826572574823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 64329148440629) (.fork (leaf 69826975260727) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 4268551) (leaf 70927023824959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 80823031193603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 4571527)))) (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4424073) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 4473237)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 106115288539289) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 86322065793051) (leaf 102815008776219)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 106113677910169))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893785) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4538785)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 1039938548413022026771641434148))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571557) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 105015642808487) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4571565) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 132504104607917)))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))) (.fork (.fork (.fork (leaf 4571573) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297241) (leaf 106115288703129))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 105015911276699) (leaf 138001528610971)))) (.fork (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4555199) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 114912724066501) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4506053) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 122609976598727) (.fork (leaf 4407751) (leaf 128106595131529)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987)))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 4587991)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4587997) (leaf 122610245099727)) (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 4587999) (leaf 4563499))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805726941411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 136905372803303) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742)))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4489711)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 141304224751861)) (.fork (leaf 4588021) (.fork (leaf 136905775538391) (leaf 136905775538359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4588023) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 16 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (leaf 118207768354841)) (.fork (leaf 138000454344751) (.fork (leaf 117110135758901) (leaf 138000856997941))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 1 16 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) :=
  ⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) :=
  ⟨⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422977096)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 138552156323916))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 131955623329876)))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2531339)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) (.fork (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169739) (leaf 4169867)))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 0 61 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22885302288) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 29461970960))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))) :=
  ⟨⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072583696) (leaf 31609454608)) (.fork (leaf 32548978704) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3137683) (leaf 3350675)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩,⟨(endpointC h 7 0 49 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3792931) (leaf 3842211)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))))) (.fork (.fork (.fork (leaf 4137123) (leaf 4169763)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 35 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 38 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 38 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 33354596406) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 30133452864)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 2891971)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3350595) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 11 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 27449163848) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31475695688) (leaf 33354743880))))) :=
  ⟨⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 41 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22080487500))) (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25704366156))))) :=
  ⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩,⟨(endpointC h 37 0 47 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 33354793038)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 20738375764)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 23691395184)) (.fork (leaf 26241532016) (.fork (leaf 27449491568) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31073370224)))) (.fork (.fork (leaf 31610241136) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 17517478012)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 2 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 23020404860)) (.fork (leaf 23691493500) (.fork (leaf 23959928956) (leaf 24765235324))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 49 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704759420) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 57729259741193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 44531361898509) (leaf 18143082831881)))) (.fork (.fork (leaf 44531361898505) (leaf 44532435656713)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 47832447000599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4276503)) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 84114317434889)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 100609542250535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4358457)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 69823216672799))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 70927023349823)) (.fork (leaf 35738356228129) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 841863304062557165278745624596) (leaf 53332555800661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4325725) (.fork (leaf 4391261) (leaf 53332690034775)))))) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 70927023611999) (leaf 53332689952801)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 69826572574827) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 64329148440629) (.fork (leaf 69826975260727) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 4268551) (leaf 70927023824959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 80823031193603))))) (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 4571527)))) (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4424073) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 4473237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 106115288539289) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 86322065793051) (leaf 102815008776219)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4538785)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 1039938548413022026771641434148))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571557) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 105015642808487) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4571565) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 132504104607917)))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))) (.fork (.fork (.fork (leaf 4571573) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297241) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 105015911276699) (leaf 138001528610971)))) (.fork (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4555199) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 114912724066501) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4506053) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 122609976598727) (.fork (leaf 4407751) (leaf 128106595131529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987)))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))))) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 4587991)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4587997) (leaf 122610245099727)) (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 4587999) (leaf 4563499))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 136905372803303) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742)))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4489711)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 141304224751861)) (.fork (leaf 4588021) (.fork (leaf 136905775538391) (leaf 136905775538359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4588023) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (leaf 118207768354841)) (.fork (leaf 138000454344751) (.fork (leaf 117110135758901) (leaf 138000856997941))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 138552156323916))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 131955623329876)))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2531339)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) (.fork (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))))) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169739) (leaf 4169867)))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22885302288) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 29461970960))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31072583696) (leaf 31609454608)) (.fork (leaf 32548978704) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3137683) (leaf 3350675)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))))) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3792931) (leaf 3842211)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))))) (.fork (.fork (.fork (leaf 4137123) (leaf 4169763)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 30133305390)))))) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 33354596406) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 30133452864)))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 2891971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3350595) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 27449163848) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31475695688) (leaf 33354743880))))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22080487500))) (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25704366156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 33354793038)))))) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 20738375764)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 30133633110) (leaf 30938939478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 23691395184)) (.fork (leaf 26241532016) (.fork (leaf 27449491568) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31073370224)))) (.fork (.fork (leaf 31610241136) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 17517478012)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 23020404860)) (.fork (leaf 23691493500) (.fork (leaf 23959928956) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,258740527919806058192113666,2416720113589386319141960028174,244597423605448176702958263867608043540,20771693305280312827445610525757464,2535586541190792238241093783577,22068717640356341833933166460801050,305741587804228498985678562294759821341,43567507215594198805125342282715173,42512821916204311943080085215842342,4536095224758256227553485590572,32886730854116157514563312765433374896712696565808,25151990491887668129870123727786034,329669314529127012267222960764056244275,334986226631124635566015799560618381364,20203458982723172365131824190853173,204715716399240931661029344854877540408,43567269502090665129625028923592762,18012919138707878290834009507958847,37930991825226651537489,196739373710084838569004015051107209301,233962301555033768375663631139632320600,3169205089899514502266808701017,334986226631124635566015735788138664026,145237708892,3644650234838908657026756776029,2439314167801031911181859215795346656301152,337644439194149424428049649083057311843,3644650234838908665822849798244,41216362200273177183272971102195815,337644682622678749505226878858565652585,271179793743935201530920368754601496682,24989711405599679413259709092335724,147387617389,111951057007,42269670743487100654289191162679409,149531234418,129667010675,146314006644,139865002101,29856826167367962444069992996016246,129667797112,146311647353,3644632100508856551023087980668,304677643984648196863725694,233962301564917945434128989302559871103,37930991825220477128833,303083537579696611855188474320744878210,212692057929625910616795628322530791557,6154882267793533346930356730734165266135311712500276596872,2206991148294064896001969964121238533673771585601999573129,3169281252668872079474821173391,196739374274607258476056057037340283031,25962752021863400093065534578921626,2416750340277336151345822830747,212692057335377215059369014069516308637,24015492156778941693797094019338405,1644360053834124851057981014944967000494246,20528096378630978767029331365859498,45353864808603779470859201558941868,24016036828635119678110564402598062,20528264717921630841987060077301975,409775634359561948819136472532409059895602928597478525963091611877,112546911607397776044286712184767738778019303297279,409775633378764802664967603183066962519405051081485487765586219339,3169205088866370713557492830540,11927483071150050250929978864832883,21695965352583466881396,43162096766047774152942870219264391,8444846467283085855044703562792043359479207260676126407378477454414373317507955336491868203618790,2744207168237486081709775533309288062390768,68633302739554373082536011397587697811662253654569990708496204735624576560463672287871439717754049009,27499577277257460547169445120897914814848853551423389220036272544163828211,24989711368122979023220606944547317,68633302739554373082536011397587697811662253654569990708496204735624576609989737520687668812786536951,487119369646568657009800775524491903240838303001589830194471670271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5952811308518900437875926052440803604299735659212638744872410949728984366022231679821115554643072318656637529200610249227131505542287372877789656071504106142434510701318897751146150746042761556817157944688942758523521611113166605327921203567533560225115186644487285343554891299570870663501334068301698541326050236709188064815082008143733959186531734799501520836799752553202330446467456979890625742944232136946071263272798982264634403215271235963641252079850787558059015077428148733287616613336887627033638174060597987542848754771714282138662761041484773208948656193805202948595089180960329846377522389820363521312854642722469789815627538658560590197384224219667973261168955501523809714077874868105355591042337191428706067211067319606047063317483160210132883835416159395652105573988222456680487728228199959072588673527868170267590154482854007376211418995400160788370890727208504398296688384873413535775350536633420299733142378516277791031394143466037736725043500149938367765006926838879133442943771965530730603026829254116517914812008120448404570740535096549114488823601730758218882183981779494602104580647855264618605352264329484506163102505257325274304670787872723216590058912681496864522679858785301815575349224623724144283652795960695078313409582696460176557472111374909697873678104716443481879257363841819387155293333960621222246490979336352117599644143103260306653616552032755312227353207387890049765047333764781814576335425718853892111279838909168757102703485247399462166803622543829995472159271455600013930967415303469522179454660233940450546888986832366478379295506764212772753810090989198321504084026111494591720218328047000606316418379853504741048076967158474801825157071129543771169240695407140097467535481102067815168689783240938213811063005253230427196648775510279997336371003413087927008216841069265793680121118330451177176863801019955657825060886025912760181694683932793280776013296786401481197512032790455649549885438627717762604248719026166425588119274905632738607777440477986030150498724994088075707218709362661389704877341345827020928113736307680996620387154459982720916803474218540218752153116514509298622547552875595532772645356726233491767569440832783795332830668416710867328816891469215991050608456343470349862538818049442103227793041467764582284933217583319914003122097663071409964211760193012334449954876320081297605040144420823393556247686445455080762387685762202501974853909536426581228898165253882808142853380343495264770663745422958857338051889456886473214449518677356729710417769863217971702028210699637805360042529236468872368652501143853064689752989069183907544573245210914000972132307754318060857062921033355693629511159873888877201665678550297180681669932469341182988474268508148276692614927569870961235698988796465762275239853148968754453769866253800788539894563941818983102304540886708593013768076702385399300479576590119477723843288383517369676800123056471260616343650554573035974970112100731212402709862685571377403526446720400788042871137787825176663588266650517789425155334753468503549282598455815397483428361256384378674118553154038693627406748687302891392085451537727034869140704740604210286171620642254415619174996850220019946904611941678005684276086)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290067,43242750948432238402841872903017154,29858083935000943687662457752916723,37889938074459964754846613085688571,285803329829594543882776625237187826428,297767842154862020708585894520412967679,212690516010896621932307325074059301634,2911758290802637286683556647687,37484091780545179706195625076265737,289791500535351403257753963260164870923,1408686132440504643367843137582360346667255744609556857810939516897553807282005569412602039861039727084216819917851602597468298121997,271179956122054274810828167504234025744,4912455596463784758257670165266,37321971159045143031472553543996180,2221506200552036980309000792616955120718613,25962603507745050016945417319125783,289791500822561956476607493682885169944,311059879228909325849004238567654429465,311059148824479106845913790120268010266,34887794776707811614253449079100190,1481023850744702943302068360190755915174687,42594189297145527381072347183256353,212692057483966287548203083734434747174,244591987919657472650655796081387279143,2504646385162247045344412018594736892187434,4912455596463820795857493037867,5618723658712022668421255516179295921307607009983870967534301152041918628648977501756884271404472701795567849123703001902,94535326080630398502096597922764277486445080346498231991846614773430952368229834709776632490787153969112792467233248909614437393560758227760,1408686132440504643367843137582360347468417944400799661343430228142654337198480259202897547292500203212049434980181538603283565876019,44542568424457712653901311507501877,196739374274643526250824648695112405816,41945152189828673927506035142103865,334986226591504507170974256626002563898,24016036850396227171037260188619580,94535416946571769040725922489343438375227751119185735595736477144474402685848202490265208119034501432962240127256814647631155183860838404925,2733473160643470340087429075774,180789044280418483373714350468254405442,40242687689799242288995239051301701,291121134486348403863161126539186869062,5538028350021806774994508042054201800234803703957957732758343047150023390460951214424707854114468394563195874999554642762,1383005856507937219655295756560047774142849795557299021,904031575804392245143645056591249485087655456158094160,204715715824799277322554708348766393169,110356576607101797108096338200095887757124739273556,1481004570367263352856031381048371540398934,4206555756633244533453175520038255678815149433355798035422661789166725988274340242497906675917464934445078445564721468247,5497680695676698828281135106039761615980002329770409791837991467437049799282760839812729352557533850163030031551095214937,42837340469862738669863241236419424,43486615319706200879726026239841121,5527941436435529788316165408836671911382303569530127254878975756771510513603270697562295509041285465375169521847650849638,5568289090780637735029539145899218971918705222543083872266954809217458132697283841228383717686287618991355508909725029223,44461359499843887198057040104985451,45110475893359959425771834543510381,45434994447018386152554990564086638,138791064431,138791326576,138790015857,138790802290,138791850867,41944676733798531495709248820712308,41944914447302065171209562179834741,139865527159,42269195287456958222492404841288568,42269433000960491897992718200411001,145238496122,145239020411,145236661117,145237971838,145238758271,5457333041331590881567760567929107679162000397932044497982384942258128152272924927092531436824464087330823900875406283648,5457333041331590881567761368977214555443600676757453174450012414991102180188747696146641143912531696546844044489021035393,146312434562,5497680695676698828281134304991654739698402050945001115370363994704075771366938070758619645469466240947009887937480463235,140937696132,140937761669,140938351494,140939400071,140939924360,42593713841115384949275560861864841,142011306891,142012093324,142013141901,142014452622,42918232394773811676058716882441103,143087670160,143086883729,143085048722,143084983187,143086752660,143087408021,144158790550,144159511447,144159576984,147384472473,147385389978,147386504091,147386438556,147386045341,147384341407,147386373024,148461097889,148459787170,148459656099,148459918244,5578376004366914721707881779116748860771205356970914350146322099595971009554964358090796062759470548179381862061628822437,44867086978116139380684467528078246,149532218279,5618723658712022668421256317227402797589207288809279644001928624774892656564800270810993978492540311011587992737317753769,150607008682,150605697963,150606615468,5659071313057130615134629253241842981844008662996827584922280204487866247742990645422972480049474855411753836185777181616,5659071313057130615134630054289949858125608941822236261389907677220840275658813414477082187137542464627773979799391933361,45515985370857447892359396239479730,42269848960903835281478738002482099,42918886068220688735045050043634612,167493437809288859307717168816780907445,42513475589652959781402306807206838,167501226254634700615339458422335738807,44542112777886345611356556604085176,45515668438861625791706024665813945,43893095480028267547037878207058874,45191169694661974454170502289363899,45515688248320401180953658309940156,159523424806761728873311335728447427517,19148456740462739700920832449975230,45516064608692549449367529447625663,45435014256477161523720047385777088,162184964378319169524951593471523165121,25963197756440607443559670334100418,40242836246231619887554211526120387,4075425880011643706634710674311748682770495181202913743812767755402489506361699914053317583269991921428091494466660176836,37159692081219635016118158491751365,4700814522360816914288995351122489271578295023964641709079908379772920180031191375037236510549742395198212432988628685766,4700814522360816914288995351122488276931822204391357398315412086131239979118889780341801629621788608879218407921877619655,2931508511770125558515583161288,2931520601028285667213412930505,29857420399139886651724736125899722,3169281252668908119266956415947,3169281252668872081673844429772,5070913132336882679712627823565,3644650234838872628229737812942,4417277155518394959670354580431,2674044787859293618926168249296,216680227991626147812073671582868935633,4516285765982939033117443494866,4516285765982939033116906623955,4912455596463784758257938600916,29856974740725743914825768683082709,3941850147122770305940413682646,4952064842608042356492755145687,2931567749578026538715247285208,2931509719957967308410813944793,3248480404358026903089242706906,3248480404358026903088705835995,2753243933792595895187973280732,216680227991626146631373964474400740317,3446574989898129970780940669918,4714380351965818014969986159583,3882421773157893877671758271456,4516285765982812925730270483425,4516285765982939033117445460962,4516266421989107470946063881187,215350837716757361802056450171237143524,4912455596463820795851050587109,4912437462133768681051288769510,4120135278462438794664872514535,4971874301383395579727426819048,4892646137836059539611008308201,4892646137836059539611007259626,4734189810446059357424277459947,3406956072347351475513652417516,3090043418600422826864724939757,2733473164185317266431576445934,4437086614293820249297305211887,3169281252668908119269104423920,3644650234838908665829293298673,3644650234838908665829292250098,2931567749577900431328611144691,2931567749578026538715785073652,2931567749578026538715784156149,2931567748397308810611199841270,3248461060364195340917863093239,3248480403177309174984658392056,3248480404357900795702069695481,4496476307207549781085215986682,4476666848432160529054062220283,29856826167367962444069992995918844,24014927634359034497631122274653181,28559851265248772635984480359683070,25962603507745050016945417319617535]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2201851352393436576101648175313669491716065303960431368381303411042211726710233539457540084840407918817212495080595541952304330452715412706980680820595699519523033083998258828791338616141534521963027615477599198668845412703196910282656168618662763871100148548714920729734558112316683488247278638744144509807231151972334139267406211878822517668472765381976814444732781759065425824583514067599447763829537675538536151796599581069160396044515839997336175100208200217148417616856136610480889427586057463966340141222243582432193043707221121718411200840341653033761919338330778667348191565598594662669760057718983067401694554348827543704871658005201533056469164314451689655108261245756966683150902011441247533839184997477081525133372519689210786267829918380377259289554335128932324128062959538061120221746686953008877755313682532222706444883564799521731864494302047985254232556542280344295757242528479138489273443405077284989007277650464579655540452145689668434771535699410224968110135554398189891309520431827160447106691548858864001011368885033387393203691197800196135055546122519755278473216109915853338089431902541790084541938455411249521556057073770598967684163842711863800580470660417687622593002629844652439531575679593657012453105699589431409379886099456776767214635278082240017424385941272813131745404626687111653980212939718039800814648372275043920347888844568834345849151199292693827500434826661500934479613156844382281627216637848052310794987599558847903878753208140560591610780390058315929856038788788355442068657182618965195227391833135824454713423719533564887583683305621013245389778625937430937167788925777720015209328203686840113309909048930336690158419694875106913797059757562358690386172764608844294034944490132141280772115517168728710991963269737237628267774348752890025521349540427711723598054135555783530836329327126335994556915432087569639337983952761905699862041821068930354448171699213746730614604215756376132285948422486348532097619487687793981633160015088152970280148005885151103431443886639798459472302786944034726489761129052738714793414646989677381766794308186269070812667866959889003451857832466177204972931224193999268740974171760687853063743204696036413184293237019521874966053706409044527419707131969956691351214524784155378163292563763593080937083612137165015887442225041089317844044559499102740875055285748973769312394115094615279289533841576022053388701057140658243966681779069862410400628416047355715384636946202341547673588837109574791972857768736042412343442257045417215473993048910239971891822511706462294019702467274260020240363501436089080296971148951544714213219017869164146157149243516672726320375728107169494166327053524441241814026870990151592420961973436236476686339898964379782774578226470989899369574141870462243984704984987075794058413965951406932793575784319900334204995404335637531583484787470340096116094921613234140241909362934481236260911902027837640828707797618266487438836319798599551041739816578518409594899608631830587053889155131441573206068106962632461678376014157501527469825361666667325125865324169199131860799960636793596020676586833220140582785926198059625857612212521931888868259932672631189906599493646059724572112369470642726714361204949606357595165404933315316704991476127057809842884770137556898029852742377028450865206503405718763982097010468304645955602207975207239671023953266943989065546646936233992477149590403131752478418637718652923592180837926983574893652679033511747536806668422263111853125401698014788761471445379637119530984832628793496365531673104147110653603916246677515168247950710362751065227756146260598076158407700542222560057325736792975805422924666381872243173246307406803808479583392090617627773395607730037714806802041271454286462752661757873667035507914868526636)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3644649025913053013600563106816,24015492156778941549673108507726849,36348613544294680262278551577203714,24015492193046716318264766279848964,36997502145959059064354061806736389,25962752096817538851015082238055430,171958756401428789473613664255659222103078362353457605391158567148128818193084069272806468833772252377277453667782729310578775047,4549711394572603867728902718383357571207631881,35374939035030261663501614721930251,354244615838900883189965544579389297677,16415090826825700055800637296482070841635935250,28559851377683448706738262461387795,1481023850745019859579198114395175669470229,108163253709872121097190598311940256327146248868887,45284896247279860025886027029423713220356264396186480838418553671498191806072815619190335464294988364121741165136139222357017,1481023850745307100354381416260042961982490,29856974723800339718400574065513500,305740289611161948329642283204863235104,305740289611161949215212099532488086562,372203474579307724337596985681841820708,3479275619725248328983523385117586881175983142,244591987919657472651178308204752180263,163707363415856724000925370810305104239307542402090,212690516020761455292052988652118086700,5527941436736179984164276650332982080226353627799495546262786514422447252780440711258958437232907913750834911916159243309,37271235744338771046743984843775147452270414763057,40891804032532165086670311747458099,233962301564954213651349218352329397300,372204367015233805325378681560091399222,28559851377696583346971692378362936,28559851265248772599960081387230267,334986226631124635565961729976810869820,30994037667163149499325408216028221,204715715834672574343773432228915319870,24015403003335005581424214561461312,1644360044828210083534873206837636994733122,4516285765982921018718397142085,334986226631124635566015755579347964998,337644682622694467902191211262225814600,37159860451945310204367207345001546,285803329859305104825625751834766808141,28050691369080579026262532968959820620433103412027760604904287860177973325667454162002,334985658634516796935778865867843703891,233962301564954213651331188558778078292,36997581374121130480728698708563029,212690516010896621932289288684243522646,372204042546194121397460360335843202137,372203474559489802933572223882201470045,11689247383056670487093159621248512656977595266554296360730938188737909301543571662103597392241296238074748412226709650243221115071364384466986439779,40891843652660117640549271938536549,305742966938750860027394045231904461927,1481023850745019875295676635358312045745256,253903155390880393044860577660962051177,180786690887019922300633359198328099947,253903155390880392306648525745857991789,36997412994933269703086823031706734,41216362206313673940457628393935986,269408099156990343750078204944663368059641247310124147,37484250253795169763518807280129141,171958756401410318279921592619373631124608590242687862936473595428113622791925025692646423366314520282237894513250274631869371511,353595011675925481313622101479824364664,116933333724601831631168808249352161979095040955517,40891873363221060705815666282468478,233962301564954213651421275947709502591,337644682622694467901488632115015619712,305741587804222453913786439643521488001,2931567749430452586125570872451,285803329839493228493781202322612229253,882052314252975424582828020148779294509646996584400318874365531273,36348613544294680244259755021210770,11539956796952614038469370832712902060311552312489632315686290650275984603572578775916030779801122816386795855134927215504783900802126997,4516285765835455165716335203479,36348613544294532688325962169226393,40242836246231619437187652528805019,329669314608361220295993045049566205085,1742442458414731581779862038066639269794980,2931567749430542671314674816165,2931530272730134617810258924712,2765985240045063563448456260643141984326826,2931567750906282192812317611180,3248480403915305045320213468334,334986226591469448026535107444248155311,1742442458415276285070030045950112242635956,348928272010818129802198241841128772790,112498021908509621564995761278184942437810991697582365762917561,110356576607101798487359663146360226311469650941117,200727545178486508242608070025156170944,25962742118343085792008941171905731,334985983202585639082281626363433325764,40242806545342526317200218160272582,334985658654310537019091836544430642375,40242806545342526317202417183528137,334985658634503496390561780943600489674,204715715527663444600999124053932512459,196739779833637423912041247776539153613,19148842992262549350840910433326286,2814859607507293618933214021940750292456655,271182714529760371142857923549102609617,446096283949101959950210260,36429713539850698912568583945589975,26611551472501694385977413647635673,1030085803425866628615685379292,11683460271360928952060639893886175,24015403025094932410672598896252129,2562385147830997679828429145501823319141052348693352527259033794787712080747559284768619643389946017595786809528966812899,37484091780545179634014868556158180,1101589333251067489066889520813367703064002036593366245,52093929536524157818090,244591987919657471765212080543328802027,19148843016445345784024781799429358,86177518831,28559851247114885305742838762870002,196734181561770645089277897438253913331,334986226591506924726925142144591860980,354245183993966258135752028319805183222,289791500535351403848500148974770361592,196739779833637423912077283177338770681,29856974723800044570495402229896442,334986226591504507170451836862151267579,26449272401930184010181749831210236,236968727547448260767086522290024252662352056466834517009813837057,20528264743312024857154649294214403,20528264743312024857154649293165829,28559851264039846780347651235779847,7405832655303098032851550218666524904986062293192180733193,233962301555014424824607943530302182669,233962301555014424824607943539160552718,289791500574969112473386983034631886096,446104400660633770826765585,159521477319078196647846131822777865492,289791500535351403996074101564446774550,9024387452232821558911250618473614195940164889310489744667,79197345056,1303850249045801231677106430577861397399660601766965425664819925363560985513651602563212088615,7258713083013303670230472422430194903333420135508447860010,66088858179353675268031404005543874539000007140844163016267056,128983942544662694295178733459481759675131256476981,22068687926168621525962682699879734,40242836255903469112283620210808120,2765985240045132897769147393483157471630649,285803329829580036330057194135986017595,334986226591504509679803576414528869692,334986226631124635565997741180838483263,5659071313057130615134629486950986017315950717083231614913668491494723575686210124514674651847714627772032102650150491457,200727545634048443732645679314963469637,353584951521513355536728045205090014535,25962752096817538850997489246410057,157129178440825475785569305188822543174088672089419,40242687689799242252957645939316045,24015403000916416018380011912566094,3169205089899388377286107469136,10794834846150292915268020629002363708123714898,296728714551664012925327803650626100885448857810607469945131023466586731287894,1644360053834293268931615558167771929417048,904032306555553959085484315401121974477038676600952154,24016086405474498940258565040117084,372203474579310141894088338353777874270,329669314529129430118826156826532681055,4437078158896686718790319641954,291120891097433160043116065561255810406,291121134486348403863161152928271242600,29856964832369726425382651124258154,305742967166545125882749791263095395692,244591987919657472651088141645614847341,16415090826825700055800632573809323406120719726,25962752021862366931282223063635313,212690516020836410021160769758677702002,679722789401933317264348040274382805361082082609634451147334844037171788125224094211178563047343562157137722578408820,196739779833647096794409754901029819766,24015095995414188626730668753360247,4152127990820226573958276153550868164364326363594021326639509989856633,353584951561122601090581810463697343867,25963197680277837977869680838186365,289792230989307687936742755783931467134,305741506674584039602324779197553579393,200727545178490136053102600837240395138,1481004571746694988077252312197259619046787,5427436234807343818367428924804,573829897749123158482543377822569369742654077684491869911549326920317380263536350139380042124437308658809747940676997,350936555684355638941192705867319154055,116932263533857540553524040141639520911905914099083,40242836260739172552926703639762316,25962742176372263093350481607529869,40891843652658051298895665718629776,29856974740725743986942745207379345,36348613611995264102518327780742546,24015403004542750683297541253535124,337644682622688419878622027969315345813,24014927634358739277657348667315606,24014927634359919941346655232824727,180789044280397931634582743388680099225,24502874167286566609022247913330075,289791906767859638938543304787067803037,24014897915335315691232747059418527,40242836246230733993472114470327712,24014917721167018437698118224188833,25962742176372263093370273354126754,212690516020836410021178788556307436963,212690516010915964745421141548668556708,334986226631124637631780853866942961062,204721639615668693855384491907104249256,35537247862103076625400500556862890,36348583891762914624417102766183854,180786690887050145888953636101090940336,37321971167507476194809173950993842,271182714549567412066571908728794912180,45284896247279860025886027029423713224334850287464773975661611656672758526876464825569117203818700179267017141236406226621878,334986226631124637632033121417578681784,351586159847331051444157930458828608954,151845242107252049870055388055114691012764394247525638700994504709585721933900278907376650133955161135380930667938320184630037729256660899266,353583896776796470836774495817057768900,1408687486448463336240141428848258231900157555531290915797450633942021569462023427443079153106130392726713037189536368523352505161157,212686864563100137711684613937781183942,354245183993957793293813470082250151368,36997502145959058920225662143010250,35421351714551235122637,2703702151933648721566110946766,4912455596463262281318677255631,22068687928594884880489552604960209,65688699906450275585354010811259190060199443745935632831065582977443468009959238239969789807031211093201392866772,7908552191731582473857965119876871554300856335895939236371537119694926346520645132855138476507380757234292184,167502038204720104756529083238304880090,2703962104782417766923493152220,162184233775764140360870569237741704670,3039017943678098689530286861477002765772180083113524545296958851408520032521278870525638744868682571325089886093475451976101138634212,25962752021862366931282220647486950,1660179954054362165005181616635817576848762652448872396353181243860569638712743423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 177964251742261843174597636453987411821440233288058602730310246656293630973709204149299152341230526693126295701590836967327675880550441709757947396946957334655660453365003718863824489223074507062475896200827865360616261389951703312913909004013284805826554815915357013456637978738360690986548875709118392784400157810670449808014067232356800956790358225296108723171164812108328374143648018953532437908721513866414981488857300756937558865698906522834273154596355544390948138624996078906048389225850506481689965207798478686576337991031572520916338469411384978821653121465079101455087630065032166056553897926577297439030969120862661276434813498583060000964764405017517706689052781579054093686489286431072393341075286252132536704906800617296594332804570582901882477382690692082535259020854666223334409446839758778890176910393263623899120464611352539715782502701497515816031601470467542584818025241200368585806550504048351151415426262428213163474935695016686714162078127391241185966743672708863249199988627709837954987445159870596098665002783151562120429802781949797801007244978335889504729228598808199739188458511571098699427788994925047396910070744760338325610904788999848556984102197435618750716805680516027276016458051019808871279660011467146533787309682180181143133476617583265404315358063656583935013953880144515811759060239651540411824057292626184126290512623535517140231517153250066083476121014779331568210884183593699159933326384232753784377388954594031958268621598924416875568289638195975226381268666653520321160209693308101138520443902863862393260027868706724651314467611667793431149743548985803384039527818010672366309990825479098268449395699400329589256501730129575046441618685115942853021743046970683448703971350776414911205464010101735759580752649731969501249217445983507713028540926700100930308941132671132771104146760888041476471883949838512447570635972117309927682722569111148317260136674696201058542602662062019996325693328879106945581463558222748007582277633073092897057127452044088104974858455030732293233478387484965361768458932292350021478944352136439772636411488558729929174247910449053396836704874021892034402991672275216697974381804733140665168906714304334469182770120622570588188233856813867207237276895522331052305974169721314505277767263211236483769084865333014746895057229066762815807842150710647891033444865441515631422746361140146497809637674367172824834377867029463232585856614696141387414971434967588164710026974782637021900039317800321475466087194092902700832093121810513656056954005559323243090896802325828254167398585896726529973657899650398537198435296789849374330383566431029888417776567874954836647596945051200112259430889314340518310087304211730588549994620891841668788037829470806290782798937769057450782467651186209738685075151365609034949130749282382052128711525850248936272725771119350459781885074847306978078533131905620002226177947394426855292342641121513644125819751642013717900152095670903067159271792715344800796963311641923193888390896174511281607591337627019861825041014791729024357346772284979778641983659899228329109561864004440817094105201287784739983029539361266372717535256848155919947873778016866620450670784921905230959129150411397281422909173976566283718861278120625650876123846510466978942089721870976164002632838305944724069171128619955357979608438488113747632115121742689643247026811459035813502786441144216209951114508337460994256978991583242272044981675312151759235779359623728182689378926751936442407229511803584077871735004202797041367442647754706446295024823789524145167831323181900287203370984486564311477068293335308225104880755945431727436163777676419647518469801063436891599658082624053615677353938369224220659977885341906043903753172964376864062013147803457780302247716460031104602358816272675453483753827435343209034475378572521000468030492819213262)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856964820279730161315023364265554,233962301555033768375591571344690517670,50825521806419272311473159798975916916041957005400540793804459,233962301555033768375573541551139198697,29856964820279139865504664390113052,29856964820280025435358374872520477,312388539099347892855931011531362998113,128627488217473129243536694396812028085829345482606,334986226591504511303098972332470572974,244591987909753951450929009756027131823,40891843652660117082052339804411826,29857420400348812579478538015905715,334985658654325046490164494525854914484,334986226591490000208712833665045632949,334986226591490000208748862462601467830,3964469830562596853172932296614866439315139236452649654627160001758066245794438611447267716959384403531942379578661640119,285803330275256584802972368088396666808,180786690887019922300471196623978010553,233962301564954213651331188547771996090,26449272401929003310474641363015611,24015403025095965428340726094665661,4912455596463820795849171539903,23853846944154740722340333189535681,5527941436736179984166464001336972135144807184849657516645007796095026548603576228181290431049589914423597797089468323779,233962301555033768375663628940072196036,36348613544294975482225928046417861,26286993318060046896767398479763398,981873342138933371907235151074264588857644951395211207,2901971893439053865579837921443282954590152,233962301564954213651349202946281674697,13732644744760477662857886165045544297675492750495447062475,568963797815901823856555072923609013482115652741463455653998653145673825154499488011824456291648205330380,171958756401426326547557886073605356714515983404712481460061604207533075332791168318233402821291277406901771033816711560159139808,334986226631124635566015729183552706529,568963797815901823856554924698878618756763066536029378525136014995587442778272358232521542810952945211363,116933333969600480352173641170382078465030152787940,4660951431707867741032897943133213644855403041062750860804069273296177752160338874575448014667009053260093424,29856974723800044570442618959861745,2193792422091339154120370293231104386764196125939675751303251275264846993941436415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2087770098713040172815955587038014174638848137248359664747620081430190048894147012899782455069767120909821420318917743777473394139020446567059723182289339420596153586473386548770438445947528132444475855461919628917845960278600804093997195910322088577656498859692954625034322351598717470323726473128908985550128533603181248333576558775970928177023819787003267174974530144321407979026450091202094592335033551356485298776087613307701809657658440892815327472465866668748598207854029544164546626834438467130032517639994976823931864539197332500942063337341873335831377334494309502910801901520588186065747393679043680921456690283254761505751389260572645297113588370720930049067043344650223370220086816258824983435426425733015502505753334145229583147616638997467610618341475326962459018427278480089857050162454160715745087188159468394029832346717379184990278191050442844883635945346156345654746737549878571798472984932957431279224726848610597424310672116523120950194189288760579706904516004703011377879137839281296856016014572903590921779534335695574081536201203150160653554471205832983607320878737471705201395495499285255161531574083366240296243405934825082926407327382662871029408982785902930352070506095266083265434506114330134921897573334538297615057246405943223452201082574953181873343290541376058472563678610247838616491000202357299510199849590516783393833102098094382766299447235086835572643166612069748920986431187942212899533105653969932834381441411107619992894729888292754628318708707449175691027090220651770091422402256695632468080311609559122343197470274244938694777984698839889355161512124049081910072827277678392393299295440911772953021644644332875841674276837022033559318992729694252505705451718601303728529450919769604929871226362689621755178561766718949790733591695696716182808313164204129765943236402639550422800859257808854527442492618979491325023860815410417843723870219449667477304520864623678056184394310500166826211441876781689638134562037121236849108698294030831116443775215912025651511270443826569831839266040745740163906642495650585614088559604463280991674276310528039503201275454442722410318888797617097414288676834428796355707952603271096623205356426903546571867601579353758943080806721948670565170438146700898951314546297731936345364827706435254559115886097185348547584417313195771308383797781064283206352513241071583930455029636241724225994367807407787754405307172648358980076760465201565473057176287523196962814815531313921492558524479423804682279004032101728844958399368708934130373049087200125778030976474390739063386758548572345316219475836953786681567187426205060167211129568536072460892148446995766602136271593815590277699825438293361756179996305639332330765329356628305524352598754994421303295082701014517655120503830760839250940656210591638410319755693712811304550040595274496816960442127611974721734272266004179512605908954677920390810873760984676338584551186806126637414352820)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [69453588600573953107489614831406081391206429020505411338866789241078164460664072591833608087664695477,289792230989302851790598324310127548598,233962301564917944991317063940371912888,40242687687381390667784777257949369,25962603507745050016945417319389370,46359112196564013999182882842557198078123569813787483715845404724409697238951071331777033450035193541013337652276694286964924,3169243775968373949579543353536,24015403025097441311990608369850561,119857585710319015125355296985217002404918193133762,334986226591506928859320080425771866308,1595459957349382108992000183049648198050710214917855429,14274088619335996136739944808491782799710492875,332937597488936434269849277512065419683170848172017432113437124580502235355349,334986226631124636893911086512998193366,16415090826825781324099216635502869290706049243,346273873026142660104196315366110075100,30994037522090575153807239197202654,4912447133983083493446827645152,34888101777375073651259213396515041,334985658634503496242735626774791330018,16415090826825700055800632573953440793757128933,25962762000337853134059480454011110,35537218121317955232211248051067112,25962128094038380849515685307488489,3248491284690277327364642052331,108524213413721979672592350405842613943800015460596,24544285404007221885799452940129732836176408932555750296777473421139705615422505554320835108748731466634817013779397406202118,218001829662727834746766376423557011719,108527915930970443257199668202974454547858703653136,305741587804222453913786512211288922385,3049095516132774056459739129932759820212498,3061330624048253376424473642640382039711547320004933120206160123830865833242331745669374365622371732244380314067789042597932770105623,45615424231674984325361984683440098740270466737668621448060878069135394701690971292102930069514846006545536771148650901510425,29856974740725743986883362989512986,233962301564954213651421278147269630235,233962301564954213651331199555773405468,4516285765982884989921915050272,23059329904700641910780984190823566856069159201,3061371239492249930872467822588805111019907529756560732106830930280609478526277931091477822813156809184865237163210384528504069921059,13247584645233547583555215745448918708658477360,359054658098656165780101457,5568289091081287930879837738399529143967300284985874555045215834483675094091272270116746041090766477431906274112497097043,346274602856122754465285997056611228029,13247693557526956484682370965488395329130830273,198364873857881161654717423015028467163998455710189080406528345337329563492734121963069802179202907665528565359855250668900661631720775326207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 731559497193036058363822502715013670400864996628684960436164438913717308949209093506706557769751317150170274277528350136413488497973105441793705126935954135015588538757504843995573019116298889967963091798818463106647335572425333527318533754182268925017855760678555551825203067907624552580752666940635195525123981381421031464880898628629929839057371794168473485463194835510469288122959183153303878759981921210139209162482891005617986567781759615996589504714328891205473631988551633043102807885987899499957875256824312442742537213873124178567816565373421153022210631741924251751698818896058164161447459475031275615438260068071109747673698382268210195874439239536209878341891640422715151052260210968248686257170636456913994870704846269884274225855347403842244740568848432837421254980858921590792314456363867586974237985070499017835152928116114009266518868011463521305810039714415589227311962148979177242669914769011229663545079658859890862317190147801708553556833802621591514868398296689543282521674666172751803795397946312069939119908954920007067321927874814193176747798427036186629670162160313216913292131573716059828566888142099826580524760632144804166156108840615130505109553220002676443826491934353611689544476393115566543917093303674798003178773509000703476504827196389686094554634544757193313087926126297584916129707086643974599063496492749208435292703382085704477058054650964419481786106023352101268005602493930136641566466142135750162171366347009984334398426433347101186805320707309128700899430576222526533251638629749954278451202739267347515857372711581857614633360791732957959315394088389242858860220734513994054497225060097339387214271775920826025795297677035985820244077834721689012700100687166395951970906877100369347666810206752435279930595559277649697757977390676454786169292879974586028322231209671937402576095807761259917803089902059376240712429360826914356432054390159208074470459455438589725736554993690577875786173611185829203308260847969553069655375744544366490289334189785408635223210525667443144799285283132761869692530787017392874865130140392065750684444007344784876502499026918912933421013494574880311255729453167861442023629725355119590763328125982118928486669647825342252672340611382499257435584042346822704151395048851744375200894084510786451786039538033978909427802095387953483653532459255710480569505619447906455372422359491991737054378882205534749085546722366968050915181864833795540379008865728753954769696479604587967255910954094588082268980329808506354916428085207222713261410142597594805608077230850130908356795210712802362466571075157362159739024664698827777448221541704084880055691219974627737385610665569705906298954361329783871144073958438420402177075602199207347158668980840703330567345676858962297254665046539369777452984492785377693935169851640473926049245857056356242771645565797261423668727015144045002649018826081483615847257518762685989858829234354335625157578565094876)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [200727544534682733232712518555480070703,4640293040843154980780466292421096729112886178638655833919405531704854966965526515614270656010291196742870286115488766522,5449921675937105333832868654438557378372589431179222419180019176799839402793829043534863287362047716731492957,4536115777825355249546074102366,54455112777958980426335,573829897749123158482543377822569491159459841792558802377918503390249045413963790898100120362712917340327573266209376,1426203646406363384273394834017,21905774902143333542426947486849634,23853123972658047252902510973786723,36835133924361464179372770690439780,4437086614293694133112160033381,24016086405474351366305971874011750,3169281252668745956693143198311,2931508511770089520916028693096,4912451969686361943163406817897,23853846944154740722340325673245290,5159836853209985630387390552683,25962752096817538851015081432750700,5239044458524485725745940961901,5546266388730122256313482353262,5189555874714732338171133434479,5556111869978225804651614345840,5358043881839388128300522248818,5516500206867916803487610149492,22068687852418981315028874801879670,40891843652658051298917663467379319,305742966998171982208312261200453180024,29856974740725743968868964479965817,28559851264042208053658877703494266,13247584645229733836846057142770467518093040251,29856964820279730161315023095765628,19797969284462789248651317559695997,20445897057251189820467763135781502,20445896999212123640973902074780287,19473074317231656356605387662170752,180786690887050145741343654714395564673,35374988619123491063346348387080834,2003795266946496588842850655980383863052931,1742442458415038590910637794005344580049540,2003795266946496588841817638312256127670917,1408686132440504643367843119227649177284125027701251305332580385665413440789456552281275133796541263463982363493998848524183738096262,370973870077892906436802595395141939181174326491220679095172801729389075232977698028981494019173127860303963470692504114319956616,14274088619335996136739946431877354068587584137,373681720600139338772940790959426958051507143054871773237562418187438336197186499343578199252286777219433331469840681748356242058,134471354156624449348985499728125682831998405089931,32886730854124797821054468377034102546341315058316,1676260544721728074391595157167801099542558120644516496,107672401642208914133645998553317784974322143137744179550034577,1303850249045801231677106430577861397399660601766965414775119569895637696749212261216489151122,8018640125299105906415284522851371727459091455376016730310941383985498644572892403642499367056666790188915347,330041766593454182076881556,45515985427678732355727836168952469,15745110173908939150254142969809128699843418774,10794834846150292915268020629002363706244438679,984800728847886252752229897879882612347094704056277656,110355506171332270396523925940045996997198638979737,6669938462343471475432667843990904493600036108279608351386,212690516010896621932307325074059074203,303084186705935610504135723500771121821,5449921675937105333832868654379271828683083539122354074855570967978965170645021074746661004349996194355845799,366235420873428111374770979862055509732392066233795326229247173141978570140318020686838431775466879433481492124669042648695282345,44645758369276766894758860015946405052234662531833994740154803608651011205463542203528098714152134574192843659950,1053717844979177208324426795761812552790788022872185527,128627666623434717813040380341575231875032212708024,25962752096817538832985289760185018,365738052561115274401864581272517843893063503115062951903559425348741009498815506598044033026638889247935769312598782,44645758369276766894758860015946405052234662531833994740154803608651635637230764630873300001697649610965320309697,43893095500582367861899587016170440,359572968685800409627670015769797958602,364889718409660825759134713597160233933,21905774932368840270103697900542926,2996126126580656327903902438705747260500971013890452255718813525217444514557463427390869473820303842545971000436441848809,187572772490631346406920543339665042307353648272510088847429624827837147653359278608524387548282843456398063225052731044387996705395245685759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5906203100689497765963590744854699625472890316935501279419952861481650444693416500743701031616815152069080794293340793699387147465384629449762579636879525029192400078352688435757771930236982981527646554136903799627562978684075056278641511263191861061165069203366801113149666924424188162152654725049131151233900386292128224551222270942871861364594411159424644734324140743899257765805857271616102903685788870576384664108743346530114665643024403520983427997241094144310798314985219814434726325667450551501557581958104298584510969068589484867082987497914792066576592714898281806857798998489429387575276276404271508983142537904746960746875924210389789932286453999418141793672827351442647547890546067854220494525419910222294211725309506698737175900539659914102997004467366988920038440736793375797177512689151223406566960361567256176083129141924806081233311367467316175437247952740889616552212365598239041070605721134838673657828717987760675257317504232961648115611392715051629888701231394453907865561481719395294955905595174800012283603951992029847526493344543416321662130668563506428304940730620946080706804001933928147137367242853309959858520532401317826164870716385549023492699838160557074412409663300785204707400731668437923014736747897731936446625906939620573083273571715391920204489919214838870236478523314622462293889727072894074715294079477351524075231766558071723995829212309641365813208777527412614656167902285019911767195932944298730463217428382934143300622499467901430945294454008580440467487098708084827187473456759576967094066033395843688008117960505251425884786301074846319679760908426493412209500956003048988459024775055829055731268516392293726006648249433875223785230309309170970526792063767862582912655119813261722151825707737967436428498368437185756905100060121621602643683176886650628218572282059281454918181162264135834722302499001481067033481285457695182680661849852044198411102434292236580453660892175797919426782240040662402190207190435104276044708963558463179974039858744367366611292620827434386670820919819450575560586273876827804738656376502604812519442727696234745169892412780033361500335664377719992025483015146536819041181980026571642497329933845135961933091997659717444314642561012722194965716085404274466298625578060228600686162763698043123923735106325172175658355621724134488222922325914208705706959122644987169100320273953574240301936984180456965550819118293020803721368428402523790152209563583179800173177951043662693728344806747743484042923613277860736901977006052432002687978649977699951619330281016207654195596511568254225731028853470313841223186283144461427728543822546849369786231164396691875687296959962521478071154376145992335681271800958443558063427736266144153079129634378415142677668268946380977251190448233803757021111301731475943418209903337830878245270109356785203472876366309768639640784363735269897322273397052687982927480975483800839967762229455698311321944131402754002773096620507737442464537763846598279994708369725450635202455741972080428434743407239252912654739114914211223550829349896965615301768785723707331498438985005541314436393469153)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3169280043742926342063968492568,333656836316633303456819742737935571993,665273642082166178446395099400675372067610361156374137701910787949726152501457068375186006326075466030106,388070205934956382462778397,44542201954304300019425623144569958,4650382417505812843564234595530298122164939307584900089800320812312759383467410094913841474898616790371605051296526212204,4660955911744899035612835089075546573410157708103500333046439296129090821066225036321192524821604092883344493,364893450808846872976452720832508140732,2901971893439123215611988925883110001843393,43893184654028370315877685861260565,25962752021863399894898354881600825,2510119484355885269377156055272126339915176,1649452877679962530314422544563047181181569038484822775345377478640492863259697633830192647854729502355185700074698079856776423952905119304097210,180786691213895330479694563797010488763,1481023850745346749501718801246537436634605,1032591779732568315020088151214523000499515616254737368917944798003164933751647284240972992983726374886904,625545331550394435723434538452712268876553558299704345326750877200490399797334778767259006945645527531107478726090234,271180036964489386950173348816080346619,2703710616775713404783830343165,289786876145961771415217476801295687166,4660951431707867741037375552362983679896635895971506377446377838854365745733801018337447481185229459958111743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 51911465984065677401815272342469124382214763666476746331709653381814822393911815327517986543754994438967974695607148603518217991751366901944064196609412772599520939924854968472823873640245428422353699891753820598527322933978826283288282366311330076710675725307359109761163772180615412127636967963745304934626320006686157628011059768785376059818643523665752898272125990744339889452224160289301967769789834490780369450188729253834931158289304396929568224096553055096315672161472248998934076236690051027001268146472467103385673466084234732497010515352007227457327091923751374231595158307312105441139195669303640857773836725773913683032470820938333412400117901871247443649878316060925749974634592531757092289777762215813981337784063385116910179643770031225383386781251040251707690563046660170271394366673836111901959425178284226985747177053798330913152659986482462536903397520866642776615367418673397089977452435313902041075182139091363940514721367975747181343449228384587585978404604976911499411456067852412730618298547366552027205142580031365447605397248759037365333728855079562790588626254515212939693146381096105972424341780421093307144626728483679778437844645181634964957605016227208895532942477642790717283496068166758262691387945121882563528727438937855290937598568728045197755130554703136027577296906754570369131195172176650023661737820139819865730226372043801881884354646309867366547796562507337070832761354155325723569853596729140722946708874432575353416968396723174439547904695438863417524136625572184690059084104048850473742355460835400653022114661039722509132580346723586367935109992169866164576424843968332477095837900806284904659746749028474703357617927677739063447025499183040861292709445034898306007799607780244464187169413611831145963843088405338116923374446515383857969738482585801866150478403235893408888639652628410754753024412432299438771504299935207604769807275039043257969962711341442571854309173499155757052042556508699122524165982911832920472827680340436249447094148762980353912467964979460307489746648915361669852719190309530610171617867232738242672168498630681458565361766511016035314794285941148627716471081132160155233147263088047657294278162254137283425711897383541999439321649375411993592053827007716006194513550972364415678476530186928265165977029060081918208293153321924730549926668818788736264084654535613410468762691150539986820525495325265827768394781521381728957660657953144032879254102519234383054686516219446908322012931161430527137683835722394903292320430877572642349228269880284552342393071357938018649637914279553827968525600595920930885645475701640502516601151515703488132982728823592655899611549199591524005570420109891883426076351606068891598289713103541667029660644378486419783334311624373207384210042835841831349478752377498074769719849036313780235646687824829729231542809228866683032063422340598263790507507870068)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [205442420519380721139090284486208670100936049618656010179966494808401300338364630906355107027763570494146687327097679372890259524730281369088,244591987919657472651088220817162935811,334986226631124635565961692585094028804,4660951431707867741037375309351504646441023732424530201818083596782252619749770809797540245950784960943201797,4660951431707867741035386623697404600496968110406460795657995114112895793214603381538802810747758563620396550,4660951431708335000429170150792261755113393915619021850895845657929982543015090202712929837843840791417560583,4660955911744899035612835089120010735677287127146151591289775452744746495177831012912344237080642734665080328,4660955911744899035612835088779107969012550483231241569248529312347628787304251814358397671082444188826050057,568963797815958867330491034859043167586415424849007479525909670529430265724891904752637800036995671629322,568964344695422250531621919836824670440569816773276542646962831012937096704775741128059836490806426967563,4660951431708335000429170150747797592846264496576370592652509501314326868903484226121778125584802149635825164,4660951431707867741035386259417344533328014366978919094085976014251176354864039162429874843197179326455979533,4660951431707867741040359856076323854340898405902146090140111727826087828426210013504784976470896777969638928,4660951431708134751644552444025588682875620641613474498714718952171935451031232806981261152604732552208555537,568963797815901823854672875275782434300264762438690228305470358043292930545694834180840192949282538626578,568963797815901823854672875277591906671805623413012609811537007809412854915627278077558953587530470104595,4660951431707867741031407430514587206735159145446768351736878122972684447140485242074822331986634560436805143,4660951431707934502859934494410482694999337029660971707512616863907814919492733262575990679249575781754576408,4599945386498047025108113586667706170353020737344729660553592272328017194612859412306531639536344861477996671395969474079,76360477407054610804178405997418185543680945155355391489201799658568655020003809038693179419868165476959912042016,4599945386498047025108113586675856801238998658195422652260511695998917423358556793494695929988843190633834400425795755553,5003424393025470676846722318727400005327449627308610514521686621053692974006342522044988596640152822759700583462079667747,38182550829014212899740331122227833006315360836370067607800295096772512223811322489114604163258597039170075598372,5003421929949126512402561373695415766752960692469389828822964498664835540897896543336137550962751116686422798311801069093,38182514128553313291812771994785738239625683886420636717668188167353643484608283464255428366427935962427251858982,38182550829014212899740331122227833006315360836370067607800295096772512223811322489114577566300161620578469518887,67492380614500616535667727262727332645938892456000325760163243667409613784001958949450138911916537182928905543208,5124467356060831217446376306388403011059896053252682702365089788839153353191095892548914439212606092775701001791760080426,5003424393025470676846722118478615387742129402775325561126175877050144003070145339509837863307053530824649018809384017453,316820165114595741210973615892926798083478439981827457427217432509630184764919821396426344730312965966487037699841608161425464878,5003424393025470676846722318747771858092776298031186841810209345960979615274413797490528074069706941756289589288512888367,4660466868015708958616642645365018174570936031394858021975856145921750460028630804062579442963810212663006720153287237168,610769579226742025982265863231493839614906274122399152191139513149207428666932415882797085516950825597050085661842993,45284896249742786430273754320695988604362056605948004501876707534702806766926788232305668217696986805919681319142449003732530,4599945386498047025108113586679924904766247576709683146609611959783740404284073807215188318867275483747075327161452830262,37682752606192001229685666502081993713683464464384111223632393314565053996771892010826188195365897289811326710017720133459511,2765985240045063563446242651354296838135352,180786691213895330036846605238414876218,9048371541767018642498961886928035963296181382348410035777,1481004571746467187767210688394810408148546,297767842749079285079984109965093412421,5003421929949126512400920768765610654617837763052391477781679180085869602500037438565188542544625066227537480323770195526,24015403004543193477223899436588616,116933333969616434252208668891460359412122296524364,271179956122074826550266030353585806925,343610791872621556206735088097146543696,40242687687381390649757184340434517,850780496270947030184113091622970377538553910440664842034571484759,29856974723800044570458016686972516,233962301564954213651421284744609406565,4599945386498047025108113586675853816935122271903161287924981638151382967731372359961358760869785493517553005687327530599,244588336937369965121498335066463706728,42594090240179210680047847661018729,21905774902142890748511584419683946,107066489577455947733575308234805715739897082639289666769100395,334986226591506929302600382357087985260,334986226591489999765774803113902612077,28559851380101300345947727454019202,517868493740256301359537969932324265931168408571846276,24015403003334267657609265698479761,74556796699004270321124101234145735886000391323420360001274692934950335036111850225256041478133944388371701931668,960866084763298995719095220484887620528316991672524523,2923790510432951489693832591331900789169928,40891873363220765341770689896259354,116933333969617100732574493059120497116948065427227,171958921685603432795909237474977674756360920556342463585303014332953046809440718966760342124145282812051499325660084389286092572,156867321842132405853503949265734344481,38182514128550852534606702510192612450649293044505322020094750979842442457194680487682465960583937688980261281570,312791155741108742486530228184767426696082148644834301814500420878771154014994014126661835043530881481773976958115619,312791155741108742486530277076614798142206938940463117128457211154615338902248115698675403410041032783930125612850980,312791155741108742486530277073630858723748219087530823639576286114012601997464029394032619548682075801854925359652645,312791155741108742486530277076615162392624231264663914527564740564410334353530437974835638124867858828483601589444390,312791456391284432074672874052138203111040045533500982226198642305683093689763220486457196305563674425273175259586343,312791155741108742486530248558111493709819023506424276796270485843852823030422929068869347163529662141769715021881128,312758637222172162367551038044533959936580432657372378912869241120261939426167188599713036360992605380032015257206144240864829225,38182514128550852534606702509828310158500990526052373152764057292664272909919274120475061456760257590422205996842,312791456391284432074672874052138203111036426368117692046185896565886467866467718671131170419273899308579332324171563,312791456391284432074672898496570283375286753913666750357831358593302187308985048580976797386676322513173282501533485,312791155741106502741788099272404908492358073090553124047990447089704597240498076079764653559611499654784893296156462,312791155741108742486530277076117474905797152298307734880310390314514882751450767981234939433147873286917592237317935,312791155741108742486530277076615101684221349210630448292974081540717885287217500764677081728523126868164745195790128,612000591251880306118243440098778917180564269240103806540800956044531365855850346735870779897356609587982619402936114,16458891953818143569227199245614054489710501689,11330096293705026225103510946061609143865777978,38182514128550852534606702510192471647468780468011686957776980415346492880893327068756593980161784066614619119420,5124467356060831217446375739004622389417150986554884387762810731444811497835886803518170549910767894858851286489774530365,45367528243378641375988291565387741370785159000606079568943059882894144032992935920474464093341362514260956441763153413513023,25486202549456862858504088442057037342947045846848520452743517678187127708541239381908397963428718404303680190480401918184657218716147521,312791155741108742486530228184767730238096558915001632979017291264873700399963399192663513362012975566008596541054787,112328405395137990565956204096693072048009606050461929023286499678410392978126919221321825699011661795700424536685643930924827602512354448397082516627271,334986226631124637189058998297473851209,291120647708510662520489239448689254219,291120647708517916223070978194240380748,783580255564612590777898684939445102256959810408162112090223346307669378971690815285791589815778926587746302676382037991684372025591956833935185,5134551806570727307860771472476838071152387452653800235346179995423521227436642546817935474752514467617356147992427601746,40288013329350044786515,107069505615490646057029528997785546517995098511407721356566364,12132547385307178685761299984929150615064682334,11539956796952613998119253862217667254065307295846887564405352911178068208293799384042080115782982499394546547534728074379713452691267425,22942267014422238741581455114449021472709067448632669473234175129808087936969499833753605255355860610314000453348037686012441850256924520,4660951431707867741040857239961850973347581362326609154890729807731224664374202547812613657296616701632290666,2297891170954439507351533887341,625545331550394435723434538452712693783498876699620953409283193561359045105565868292572308089933160280874785286758254,312791155741108742486530277076116078523597112546118964793975512783407969217949246015836821434661569907218229340774255,44715231907040337174384,13470597499860768701598138407695879614551596914,5538028350021806774994508275763344835706745758044361762749731334156880718404170693516410025912708166923474141463927955316,190364379786527528689797573576860951731489330012021,334986226591490000060922708293792309111,315254232085284388378555836548599884124159764735103319712424258119775665809007928564960047226462648837901780714102651,45600675622578395651967,36997254528935653899748888864333696,241810843826534379999764353,38182514128550852534578176544975377761132861247017231823944602238096527894700833137608815660609953827080789663619,40891843652658051316932061976862596,674797538664084470723178302036134420993735356589157585757591142462855455766045411851731503038278989438574087999954822,506638763648454975133303978295193218499848053743556273617533659570568441569161,4599945386498047025108113586679927888887791244075698179301800193606230372144919789717369499123168940841705456250589912972,307070978049389141609337979003818418061,610769278558242982470648637313105807811406169167728978077574917959673413589328102517015085282116616173337756139888526,134470283181828375572295121454336536024563126411154,38674336561840300440754601240201485708790601324945197216905555314329169436571994451613562988534921185640657743536571258347412,40242806535670381890522439967317909,45367528243378641100755011795053353492155898955053299485775592134418007171195488281893152810426040533404357814049265303003036,174927641217664133226976800491738477312809952620817056717771077946760501675429713854236893697500239177176964390490280443867456934661385723805,3479275619725654016804185228305548730739826590,174183358347347382677109112855247297941243308322512752377031761091837451556353210250134458803706629906276156771821724681165932043512418770847,36749247195018736312225,3111244093912904197321054299588524970747907586910041781498296234083380771726118808694461621786186707095989658071241460719286189399970,3111307047594924030275629688387139547599572525544809835927371149757452343938429825096547246205075302061996263877545027743744220307363,555406625929409567760572181243700776640423,25962742176372263093368073793871784,81210161378834036192464308740392839219673554041535015282513010911945380542147457975225801843434168233,47371563053654512607146,696967412583814226732186496665067318255534,84176427118045890822061844523424130972740082878119731401168172140160637526562761731063971688223335789401552822192,311059554472671179879322269065293733809,2341300877963998888197227455792690379530162,1104537541719606767881145787784713431365877260693381050,539790583001399236520999231484900699464596485264178723111259185085,6694332663857071233732945315622353086419219979769395388355,15903335671274856882014516662860395318070660555591961875905541832636997572,25962128094038233149460105430835141,1742442458415276322546730273846432054681543,3044700021254004640691172359169090961898807884092830639278283172327924901115687868337341864842503387261037169956560507485130273693643,3044700021254004640691172359169090962132459998576067281667296690747137342986122460296788210972010486248968534321061009549881266773964,2248360270018290800717692248016,2534392059182826191972950082250357143662752443532125573191930392731222801014306972550318203340871218282640251484491129060772875968468,1670717783046989289344348618428988499249094692920523689301783403240655273512155293563382834326953566024979399804889435971205250650065343082504149,14767376979867085314798589668499415,18699522169053712964617281236130259432278077256332618839579601695859320179722469613529,3044700021254004640691172359169090961898832342450265072433168654743465761695129550227241982386551538112514543051203922717707421720538,334985658624599976075720290191053430748,14274088619338024991769347297057752874228424669,40567315190643016931038004460003294,312791155741106502741788099272404908492358073311435981902300123840395326380943534251198903959370302191576938623115232,304686056654878271126118369,94535326080635813707318844833599413964423120401482900859946543077014166045558600256671700836662592345827569592363584930954500406563758514147,2099763927886437872923593252837,1408686132440504643367843119227645896274526441222449859513033241923637947603674871004967701401437731202898705281025398857745972699110,112496207391879945482244676823769701351642450470757402611752935,330042799611146500409761768,886073373097388156661730417064471518078129392715046889,5003421930249776676894245857567464518047697894495511707016921247521328210622260817434871126295319861952076936335117623274,1408686132440504643367843137582360347468409796256894323399085154359900699685836053329322883547497658650252017454982485256458832289771,1922010519276003447298290273550874313859058,38178544582784687788987536550329586555673472538733357563137963318634896578495111068815152287266158834331108584525693563543539,253903155390880393044806541060623802357,5003424393025470676846722118478615387742255384568415761146796722281833455513889697253154080240728460676049628294432268278,4549711394572603867728902718473438359848067063,4599945386498047025108113586675853816935122271903161287924980633717016611415464170092464426262073463044256882729729236984,107066489577450831630405440836474270603173593462468647604822010,24941062413525451976974545396958195270355901928380451214330716437038785884762337686635850400106035904340171032003998634223803994300588029,19797880099580583540143125543133182,3111309755280172195133890995432241249829751662690391257623245339678917787904550729027819746180081263135802999611149482239419834540031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 228040192927719797750876981031494317915664319139777516405813027606859682662594193808507218870753066873437290805640808185191436597519724921768625978037991049372713482258830844023044475106628815366189907577931009078355145054976191192782440661701886498212387750051694504557351037445781308154176352057465045660044444801219291064507287158444995225726196395472247396295028747492126439139800493820366479917776516785707869570063920654723600572476213210244574537269519729506088673182773395916720812760230105104464679276659201765440294819218044736748894054648473744314230171046154817072732457079552987691781973318738116464972310001414192879900120307609019613002673096852951778465375828518071975965251963746219199735976804620456853550340829424316534375814858865929880307105085127461610825387551446084035650306955795771304073731874840412309586896422349434053798565016105675174202194990087969910942555247763200354839837986851348054117624058831804174458502148773629363508947411274292530007862008192157656628849525231479761259849540178305892374000309893175971995359930560704329661142081303634856630904148201933049412187256526235073682610473823605254938054360840659879297467564998460369497099703643666436674388409057038012219535718889070024391738822633491662247541309684205167339121254164441778305868733132121654743480417634308200260530585573140143280646361945208563671353653217573063645112813915394157621758863859416241806147298350947713919487134122796407640125700220981272107093369678056456891921886371279026076736211123533334008730980895310559695901672528622391908311848831653995656506906902412878593061264859635232879262023992513793661274449860177371010390698638425359271432298342944272655622607352890548605004540404575417947532272937896181114626239011692577154756237187786312997912582260681698834292316881028495719436761709806088781363852179380795229548215131882540994906384143617546163091206119982808684375721530528595729580558987572593027311846389409344652953578183132949627607607320957708694588746581586113821379440815311099963474709631439441144345799088970746033715280006961311921532849492330445288383996128066841714157433277591804920522410852234197288973888481596395944534527399495430998956515923775251534751582961463957593551003432322194017745058213890121590584528536285587308881286648376062289432081755344519309824113833694778444280256633907579176496813279875625745663316306158994623058456911408079958489221933539917254398778812178733288400330155887061380548867934032434119986712786191850913314034618058910570461282335818191833093471617675238611975200522496056155109639198820659782609907232607496899670855541352347844379208253740666695092372580283473806890304877286673629371705746831251365606094739333159661567352555440949109868908712672735246239603111610586325733932502944293079524309570414016940335137834072804598902182891251715857675726156799916776764260564662651627496601873088719991447275254448898257785229777113789614025768051446037067606078558420621151233386654027885740940210586416972364169482068654934208936155870476640348365566618043754150854289476378989154826647239627381878698858844477775775432062118517807199849583187510205557884238621662344345181805366834581813860362525986267095934023375213926686236349765516995129124784828762727708613208368751835009638436472940519692545020247799255410165373405633213756926246626101947384754618336059960162556049424407977776916945574780161558080227361935806548315227142843943476604654613762567919590987348590182536039872182995339653783375380121277821928416752024537688721134206371984714815285089815333921746525110872850680002505255965909198796865672288816814271321992420475168986066491594519847653310)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [625545331550394435723434538452712268824678702321386689776991075916598217079069825637052034255968529895562396647399427,5003421930249776676894246024453682370207624580040343473128848396258819272982766318747879766232695967646152327410162442263,336450883143614671251982192277503351561344080585156539728591328796465020946124939153462881153201477235760641992311707852230205465,2562387610757402067555720184231042088600882094496047495555323323227601332775041026293385520421790612522092338091273592879,290172598689319272512528438,271179956122074826550266030353587871799,2416733410593332912086616514616,446099678294150901181554745,25963197755236404044468907309572154,2009142084206316353665429595411869469876283,610769278558242982470815523530958331855116519522307630275877410130522299699144715466997327599593999516166381816094780,1922010519275993548615007686744275989667901,40891873363216485354799449295822910,5358054767337447548324912799807,28559851265248772581945684219928640,29856974723800044444341828588970049,40891804031323239267053499924095043,373681555326057764698366519061889102378354575148585310679604790425452544064560046327620633556625943835546240115316186311269916744,2800569703908964690134454970025515316492806085038167660306906143775401358087178270253937164447572785987572406683907273926364016779338,16414829489969284127477427242859373195942207563,171958756401428789473613662015093493197563584013772883022571086060295571564083891989756342961993608563301429833053833518924275790,371650791369757828648973778599632377264913964952094170171508487142277357421950641535591359046725476108226127242952641374679310417,107066489577462889866352630024235140246282740528980237018570834,21353471828328141263058691466276669593575197793880862959765804897629669147865327186085415082675518532990297799244179457008417495289274451,107069505615490646057029528997785546528875578533956164713029716,11539956796952613977944194925976488721068747112716459756471808169905671254462213354988619743450796013637414854776658133072952671560900693,1419778842311542811536492977903845165019952572182583432326512923790061324072373801577948157066198035264426329231782213667673469984855,95651886665602122897692703175720313579829099518768046736134746703255603878071450271983801692039025075184817684989748074698653052236948676696,13711494066379090365631065971282829168960264314194521599233739662259508312912252509116361363331022404093472337043941091686552598228136440572909035609,14674674404379469239460428492884139133164953690,14318020414759203727827894992865140775942463579,16458891953820091007365321505732923084446474332,234620424716309014562779574406723248221,2009142084206554078047524597867788462301278,134831242885694185532614019599237824513960719786079,37765384602290782212807984385644750947695201135815859316262393484015924467186427795110705103671180712702586369856319040626785,4549891071638355204385111628441567045143863394,171958756401428788872350064847136545986909775324530627751787531831516818904354231386064810683657929559541377498843431558166192227,1053717844979324212967583162679897697128609047432896614,8192297505023167381213523964525767975546429304649608564424626710841108360449803813397841844836627814902615955380265662283267151311519724315695226984,93547390251300693115780874041167889479332961853546,348930787247542048227791371861170954347,426761587546799704031469678,204715715834671364975213941032007901295,980554908393378670689491460210,8032388858218151860399957738627189,8386791446458905734865920932373270029564791327996053135479,1644360053834075383029894745736218262577273,904041075565377933207963028057686032226135089380335739,2562386379444708441427789097548699511562950498887514177702569095103960647127978318779985458876135241502536959104963944573,253903155390880392306702568941386440830,189999762744103641826122243552342881194195961356417,612000591251880306118243342314586122506601630637309457762534480553183408997767993392190554622034426840651261343277186,167492788663277882126284260367634309252,196734181541972067974628985725641662597,372204042496676520563914927684375879814,24015393153007870083274670648598664,334986226591504507170974276417211867273,353595012795028115630153512276848648331,38182550829014212899740344054331903875218079232424582027519319408797353807684468801334839014942290611237220884624,2562385147831162831888944835448328414302342480238618741288276073663181300060038044621814803436881402852939231950159323282,37682752606192001229685666502081993713683464649662310174298928435308817959161708531365475895929009475746803835264461481025683,2727403084962364701915673881366354912489885886415628907795750871248656306146484410,334986226631124637632339300220736905403,610769278558242982470815523530958331988509006323695887403831184860530769546111737801815257373049136293282307161301184,25512912536825775471960399290606400936110046931531453303988419,1742442458415266419026415990804232861688031,4912451969686253803995791794400,40891843652659379212262995627090195,51022670073284440457300980022875214950374047767194557163144117985160208731,568963797815901823854733672612416997752776070998333280713019481051300942460586509747687062333131499610494,291121297022968533017237208294028419456,3169243775968500065764688535938,30038732373591786207637453827130492038111107775799533454716074274737725827,204715715527662235232439632857025094020,25962742157029449853411226125115781,233962301564954213651403263748224852358,3169243775968500050368572727689,171958756401410318279591335534350537636517929954753298963852805336898482095484949665592582686203771645491470757351360998114697610,2373975297808347677849115158994580443406732,25962742157029450015573799938826637,674797538627384010917195736861051756865275823140532266616182396551699179901656206685045397285020694459347047274357135,271182714549602470915340732974861394320,24015403004543045903271312713064849,204715715834702797046487874998929105299,25513157709174282682218376104739414928141933905928956340707737,218001829811303610823643197290106331546,233962301564917944548541147577282634139,290370052970161854091564477485846026588871671232438685,290163449374457088098738590,3248480404210452950499029426592,334985658654310537019091834345407390113,233962301555014424086594065402703126946,2341300876746955265890076960502016124559780,244591987771101040273813874835413442981,11539962343646423348324343370978166597469126090592360210125626134345854453210122820320744311344806014100070052056470901706183601259913642,6179599762970097319439617323649797391513372590372863353272,25962742157029449979516414812234169,2562386379444708461585491777006324994214250059119060846309316879931685938854211144017693936798528029171762458546835399124,38182532481025285446427639976238086733434350179419828553113345231043808564201814411433832988944665835793088094685,334985658654321415137498723206645424608,29856964820279729855037263354241505,51428197183688920128089245658564695900556603827780236824551913,56542530400852196758784914371996524355833500611470239760701252087574471154,92085710267900554552215074307901727699781731492341,11240517577365548111893293619536575477559075324,12388073904242050933142134877775348298021946679998826584357203087637354950695806064434029589848260993780054195565315489360351983939902240788104454655]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 663563248877014879103576276362880144876643349831636432727824503900502591065823116165316124395380172588875765706902437725486474984275688862993611851949944032904726633280009073248625410524836905912400670181832638589999614988141397745237281987624322566651771125785464990722146087437675399155516367704024243848959456843989299618012825808716727964037294775901201343519918029440793206070906069358448311129543891337526067074473158169006753234153033650791533234064944575465730928772951974357206795870332162817827928513837420944264228450680927424908632642000630564352893843759478703356005111313023451617619620405633728418635918291851447024300043387484112844016710441117825890363057087159005189179549023555268021865450896324537262583872766278303969609533829173834594593230330796044795039743374036964190076439181747393700526947160193974419566534547114879912749854351245953267953552857347474511034877998322917863526323356567303129914415079780476899888443740302552024867927668401342704997559676935074406207068039140747036527033809863096501815506004957294699459720252156766497049183613336223598377841553876122157087607112825195460885638774607077538371539432932378665092460267809139816205873253884476581455796086248729109172035908956551378386700814272558731833108053695446856239642493054511584802550422047222113397745796697134243143736866192055232863669717249437812422874920630429827423848350404651995730238585941212511180769606618620668722052279631756785412686295658236306604435422737985630479244595029546494093989385032358434245435312248425438840466117022394057162334357178177121841109104904580695199275228104085893055453455022197817422788262430017560609578037176860746334813166307985923504127568028941694187601593334349495075670459809543810592885342029783667240304965262636492863766062080626392869109846994754134333875667349610776009551057114915005838319624962693100870151190999430428791030618355579305247727467526350818884333398078296672139299238362230824474875050947082127933227969240052630206877053509392955913992344239175878467032171200896767050253846018127717760287779542163685357849411802516440122016989225242697700296199862658331082317353933053152916714137989453953788429266699467900625532101801349579887632055858899472778678165663330719684687018255134205717153445544902493438078218508877007058794798146503588781499952117532471700587027212150633620056002703530209622859485825391579358851525044166984172330056124082689196857140347512979729910560001812915312242567795576301382245282290190135276399630779787305701995388259333388877522253977238968327133140955319936855372313522113977003469737436109050424114495509979251903489856376555643073098822144303377571070154020225953176850122052477497137720781656611456831763922123609475252127922017062145115222040665499008247396485795407982446077163060697734508947966926544129437074139019709975683687706783156833182129787030370131644007815283495984734640027505642531721465820266705960711999530357060739672568972003610142277656089732671093020207179385720811894025985544803668854392828016267615802420005110976983268032578197591432964192015002332811459987950688851443629036631339700172020413440622514499748120199589024992131043761516990663235862513240858687810868693056363093502373170337106249100438400778875242594418850428232762135387961925440659182)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14274088619337862504664399796668290998189957661,24015016766041863045010915011600926,244591987919674398055266631612733235744,289786876145964189709578563828674339361,25962603507745049944881226211435046,289791906777793382988576456890967007783,289791501060241607873256039778228806185,40891804034950016671849786357064235,289791500535351403258168309819045749293,334986226591490000060616461312054796846,233962301564954213651421275933482197551,29856964820279139865489271227327024,233962301555033768375591555938642797105,11240931387975900079474622160661898168431321660,5003421929949126512400920768765610655649865779803716709612185066377468064121747426852533677433978236215865202760352899663,29856964820278106415418404123222609,40641473009621571032888586251839854555076908205084292683261817624054571646,4961044892675785362607755592045693937815434208166713662963548086870711,4660953672000156857808622224417517882294117786868612401531116234314000140984759708291015861423547185046332129,40641473009621571032888588079564367647874733614913221836709971304481137562,38182532481025284979168233262428306491753412910027672793342904191500913586714373957486939858670208908874265764789,5003421930099469951592892741996059588309536315094426053477224868705384578931341478438415339872532592409690716873733284863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 69637352510172524091759965516606474437783355045657780779408626166543845394929360393547776470137536264384410078163700968328397671900686781117018423023254849782244570491285181990310504919279549260308591138373163917343837578366057326921032081550882687835135985816706692100904357222162880870063911072502601025886285427838800571510996268012780968772248217959765943728817741087246792635105115394350318949981200296173230727801090073069916444157261857232168834703682494360258405613247957453573891730492341559786352283038529976377009072887853118232929193930227207279779844775140175220429899620385254096699055012947670773062653077287195677379027351608779703183311396575299968246491524872441136467958575561252791445086365129719095717222679249230084074421783412855569184287320570412507926770799788198348042661777855406762782668974526190976548265995594359220471121829674840577634045490695395986714756056170366975700270493413318025399246741901368626396210316611248643569033195769518112384060906628049504316452669092914509977785118846974477786312180710209700152144753370452706673710229179479149329724501752561236248042027053648293643056316088177033647000792198073989628898105754416857558549945960185966851206307621031293748546525417297639796840553781571896291937621354042932309885050566555431962351891628871591599725068130975840971262746860151858057919346940248715173370798944625402446253731905338763157548294620750276853876832716742163356631282882300239626591484010295404221401049005159282568897765879041416140944118820728019695226500814396872200027661775500608086824153487076256011693524782919298651381671578003040975818107958358127418225066939921538060013423956447393218676859963702807686227464626418583157063942868731591794384259093720876949456111200888185569746231849441601445950908074122963653694691699248760429378012093496655420724414610688221580374950633613014101897995927045539554908842212463040679926786237271913270286415437291302883041587451924477118171434527922411007483145966834492837012011396114448212651263263485238530964175435889631422210739083932412023778808711490737369877522575026582901706392672993013780359502494196517355193892751652045803620566237766356553039860502092895204075759611652938737286155906828518396356189610100784750294903300921418632409546182746360149796011061913918132918056054475779003262187402322628444674487443080368832889049338182566088896198832171820763848575347933671039969975895504448919673850591908193773458566429400585074981671547512783348719862382080142702006891169919881426643120354081481601299417479176054184659084053906693938070077494800666355018877910612243552184752906067452107077339578619383887230654044660006329046732933791306127792893806792651293845120840744706662469772707483816186191425727058043424290891250013539165732688408689575395141575180020903584850806472199723528314961796348)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [58861759635148802806123765577677272310071588816921656580005631363255477332,1677031148742571843706129654745170036008097,69453621983530474570522034425207306582396687015967674791325433057441638727084381742882230299370038617,940312151044549155384753607892717492409659246058622700968926441499497078042918244634029940576437232433701798513018124008689915588887974246138765646491657569,29856964820278696837386727805330787,334985658634516796935760783291291805028,92282754663578843303433748053931021859265950303076362074702075452476706891109,25962742176372262967249692041454951,1486422505706690100470352123051400514086249,134831242885694185532614019599237824513959914481002,334986226631124635123293915403310081388,202841655270497524387394822939247370243012940743053103081022232317024554329304166664999424058438003768826734049347990588909609481247196816750,180786690887019920381739585985157637487,40242766921589124326005875112584561,2744207168399913752238682650976444156224882,610769278558242982470815523530957967738091713999495090004723655450735774094829415525655022658222310248728831184708979,4716002118273402986734204837056911775814834480253448190520869695035540575614534021116081928330353686278677876,24989711405599531839307121832535414,379096925802211191122297474736110096642192754653293261027309630082931749739253421192477584430573109363750244155418369777958233463,289791906470745565996116862691509183866,233962301564954213651331188545892689275,334986226631124635565997719190605931900,312791155741088583961929299979234884624746895328735437146967610204072490093099060436775094781425398851522769696433533,312791155741088583961929299979234884624746895328735437146967487598435967893393815158496557631862912543239025348158846,312791155741088583961929299979234884624746895328735437146967610204072490093099060436775094781425694161577329528251775,38182514128550852534415197751371445877044298746183525042354444604989317638317756400943806915096706040978739406208,312791155741088583961929299979234884624746895328735437146967610204072490093099055119619683108810052600194477263529345,38182514128550852534415197751371445877044298746183525042354429638480953111985885493635023312167126518031878038914,312791155741088583961929299979234884624746895328735437146967830883430374781094675337834005705049613085882688559228291,38182514128550852534415197751371445877044298746183525042354429638480953111992531633594136014757079152649165710724,22478465324016283362044936597939645246340605147352094456379166997992588663874159265690073136435046973380792326651104079226245,312791155741088583961929299979234884624746895328735437146967610204072490093099059772566774796437880003624424739808646,3228125138764376825653860894303744077796756987931968594858585920583978909730639500453557329552730198647062366340853638535,3228125138764376825653860894303744077796756987931858126475471163163407963488944979670318239973051730336210153668874446216,38182514128550852534415197751371445877044298746183525042354429638480953111997848707915787924564509687337650857353,38182514128550852534415197751371445877044298746183525042354444604989317638317756319893403917592476260059087742346,312791155741088583961929299979234884624746895328735437146967487598435967893393819810794542876649287739629385015207307,24957425206979715608114619276869399258235692854101178059799333460925165782703688823178797545961817405289304231171791620515212,312791155741088583961929299979234884624746895328735437146967610204072490093099059772161096888967462399619239556261261,312791155741088583961929299979234884624746895328735437146967610204072490093099071735213058953210613681787960626881934,38182514128550852534415197751371445877044298746183525042354444604989317638317756319814168498866674837906006320527,312791155741088583961929299979234884624746895328735437146967487598435967893388369976011824721570382256785224460510608,312791155741088583961929299979234884624746895328735437146967487598435967893377481604884352585615342360480196367328658,38182514128550852534415197751371445877044298746183525042354429638480953111985885493615211433769084507075446416787,312791155741088583961929299979234884624746895328735437146967610204072490093099071735780966422112565305753307531290004,26444801136757774955756428446136271485311033245137781772087059769639023411291296500559676445490112106608174186460032266249621,360820050377098394852156813496392093046720986554874013577550511667774075723432641193253058324200100242362433714361324913211581846,312791155741088583961929299979234884624746895328735437146967610204072490093099060436775094781424070649920664784446871,204451227295577830261674961116114118723466795860796850665876139711897752765769788074574304223528789024543617417937653834363020696,3228125138764376825653860894303744077796756987931968594858585920583993876239004026773464941431303732320661432513507468697,394058244478073342975324816199187509496674437003400650204525288487062207032610423871273773101494089899862078645183898,312791155741088583961929299979234884624746895328735437146967610204072490093099069077325004567678203495487246409246107,312791155741088583961929299979234884624746895328735437146967585684143836238877326703222660376478460951696814758798748,2955837852689190050628868616162444026238738321857527919227293791515002066832842029848760351251576968664079641221571178249283270976925,312791155741088583961929299979234884624746895328735437146967487598435967893442820471793456912344441604438173258196382,2040869038460854078043014711649919927303075709713968107683259629468423647372290806524505090786994182641258669783973818259663493375391,312791155741088583961929299979234884624746895328735437146967610204072490093099060436693965143010792169826980691289504,3228125138764376825653860894303744077796756987931858126475471163286013600011144592353474749247445629384042229576425907617,312791155741088583961929299979234884624746895328735437146967610204072490093099058442933101104050261294210075169236386,2040869038460854078043014711649919927303075709713968107683259629468423648376676174928053566794883756751475433532875092335780415251875,5003421929949126512402561507194605512174091259450570665217370768863277983184145947348514200086198804802501728222908097956,2341300879343272075559443289185064362354085,9191427786309600765838220984432550970585618595845456783714103352403082237445978493166739025708672120594393888082916351647369459593386650456090060212,291120647708510662520489259239898555830,69453588600581910461545593938066432636018502779463036657057373546067311923622282264338214165600642487,38182514128550852534415197751371445877044298746183525042354429638480953111997849519212169652189337562415118788025,30994037522089836995798518816286138,25962603507745049890820435007546812,94535326080626336726287961732075196865781952769291622735880667283782652109147291323454110094001360221028715558296438455442587656392433313230,3061330624213527457998548216912280944598923462949695778690655098148880728320647420717745090034510316739160178004197212778521595848145,171958921685603434900460294843391098450625708378376812078454454082536176313209181978192593826248544873264449246430246568600905177,568963797815901823855887250849131574361041059276820708805735915357633577790084783394835201917847727089114,334986226631124633057204518359857374683,20991079307324637994295026981337624829941230055141779006872040413329623296699460608230119158894651281045216607340830314833388,140364493250845608844886350503681518112102860630374646006949522292954962194956845249264176878891926651536790922022903367817546427418137141554753059592133455296205586405857754626842607143200255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2464918786905293743617393210322509277912748591528191308286912728005764360047030130604166502732153262151236491065980959549261537326927929554473764561775835997740626572600398393736433145547013170859488027608293248457408179707954263391051575313747729226569177837331042007603905488600501704719664919081801115137012630974445979406073262378791577351600571025166061728372837152680186496803973951932328710918673454212772939724352432977522716429333275467356970561023430246672122570846895578877107106735061590320780746625447410471162929867128289671465867869354645897804007769385227194466920596150266868533498732164751226535474404616742292315726924884490263240919523110470561971446752617950447453179092864990084533663420788532504712845005669647814070067255420363352028373257632383150194663999059148101231705247284044450648618828469494310754506257160539867715500586805425400496544489140484234078443235892719262584145640297440073702755348665148116790687301064253809561436998317386148542909678583864256053115267488919680714996232893418491568221230357575797414424942287693338014983914045824701382405066222950573068016251836549020593120845132213861941206186056613016285298010875267034476268364221826374223152337588192455492096966381124612912052130042249660692422868026808620750433588224947814323440763243147677193117931603877240564987781558445810579142550775688122035738973126378801788735507904792271302196474126019453288135593099371775594478634649100239696880274702392827971957938123350353730291891040039789287100363179480272977319759787274398501455589861185123053368890670637954240993303647768962438589462493192049492252292479297610568573008046970411367505624578643626142690294619173395051557901242867519848333085008278497778041174290975884395981605118332656439850464962732162231363904310576844929908395057978202621050698760889246286782541506980420665507869334705412878251486173247645364286949318246843998888403574243616831782673591407473841301341626657019950908611913279819445108734341566968907307277793030015147505253963731205914187378919086700964385197975332265800795188162823236187372234884222163790715531559402675912339878710680845857134927262644582162112605536095905934618534035795848278234493204709627980731636337443859280454261803059643293818135681764862514828786639062309011853997777002419176530326228529277720432567093408502520656480828881305533557797465756197639400733031643079039174010546601159441394793059451899877422735898656931284872183041099071421508659468042642344763861106928931714388765663439825251378996724884601619429897768657630634091725860864109450486136005759370725305832741618907913234710923826156012090534776969244300912538782811573618990020941278448180081158428738018279489665950378208795809195498688684444760369341751434968603202609580067016201025598867163070906781547797723766188880165759529659571308358770917732604338514416593791174502438857250336266076160624758536149391346213569142630050991026341851528377934999894000980431010467242149554940801996090774890122950621963043209505730958023086297237515392146033611730194910200965057082956904435412)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [394058244478073342975324816199187509496674437003400650204525288487062207032610423871273773101494089899862076229264948,233962302485981605241017513900029519472,2562385147830997679823780603488647378660829394578553775949506263053813515130819618707593654562938405395429664498733131389,38182550829014213366999732864019506141523466640325936815322174774486249167229249171959448389043956926010716432012,9321347339181466525010233219956230874897023427731297244439907535098523725662997111556807463362672652328216205,2582562669242649678239881768888578369761452812715103878791209369004660234934346662128649042946745839905539740389450295059,38178544582784687788987536550730137091327233384859598287457783303834291632147244544925258252094765408741380417251889012385556,413066643351604711421544338483264232322637455424240127935481653027,82372746414475586836280880970789909668617951649590429010095291968531189267619612442284848288565322557838046897957,2955837852689190050628868616162444026238738321857527919227293791582405228326360196655129455259710626634549697180034512672535745767206,568963797815958867330491034859043167586415424849007479525909670529430265724891904752637800036995671631655,6344158341141132788095177667068662409709585125829355546378207421661393261916085519886991405741609424656486087512974336878285325285124197931007715117,36348583891762914732481499831772975,13063298045220104863937035829258033,312791456391284435902461811631995958963770421583013835416658049736300641114741800046207791248682124753979921374750514,394058244478073342975324816199187509496674437003400650204525288472095698668084103963661894527960416300795905991354165,3169263123504034410500541163318,373681555305881471593365378530568810774678753061533038688899756043695175519508200749406570850261597546580208834560393675158955831,575683852328296256066370074203290762488052521024351989764348937034866384446804943257338207808047426938680,297767599320549960002806853801306007354,312791456391284432074672874051640879874626639725962309798039075725786011715670370953690706442380739811566798948640571,94535326080637167880470911655900251044381958036476407013201031834232830389859336436772865885420810965370023675893992539456099091222861293391,45191258868659568015432133451687764,401749181222527868600692429098880702263695636076588764730754569780048944590930074223785027360470980932601476940450103175919759338745770399720463437453406132676423952255,2562387610757402067555719483238059842025086707009337860891847140797641760161843965577614524561576514881240392048129976212,55660832495929235637376342772751563969626465242358828536082344605822003099,2562387610757402067555719783599014552545060127291654616854656987836656406204144121876523781795774522785256423395722110908,2562387610757402067555719783594934512349288990856598391956689668147280561253964035651418258099001743597184620847081564093,774434135626315921827311012045658868636336759980986526811802641212274866519631231691598298021941245958745899824036367019043015014088563272820708,12337924704984427614345284417842845825281047054066083086625405929935880714023425871345945124588077629822424464726790169345488781328418045567415986173,102049197591672260478519187852097356882819314738129648676251647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5430049847618641439641068241054558637800965259843274557383675987980207299485827409762223984187546255117437190656833417093765023134523986036560732500359367672511245715052564130482535497572635486564222114047888222021185686985744322481328308676746042064844166332376526494356726793808954220451021789338051181617494891921966604493118992864540909258545583349648757046393581860627192819379476884240759868185218562221803295031320516716070546160782579525997832205125498539449472691421474012952834528875882981847024470629093724829068882190900274551498782248648344134365843196783771127914890565703417793786753613658500571460732756186581526799748230943504704740776274449590201798414740191464629962231173764958942748260315771978006166049257655976864885689464296316501558491420809165680678008081652131005086639323924567028000600053577913826647902980615032494530012659181747044915483661900866867734582445307217808291793296650583201126528527908453601251520373335654365327821993002639881253440383167912429892070860672728973538405402314986766495535498190607070270574662491475038381702443115956860848763990244542015456321975391672463136660729712889517995337804462309021626257288456325603690346483137889504787502520384873980906301201622105738057340892802741939860937234614815183895313170671153440184163625365192805731378420105377767245046389458622101260378077280413453205790929352700039998644577516836778140036511828689511859321954952386999919653868386137761961694253686546916677491734009392313073504420336340700189620226799196384757700157075107555803253697607101980707846698488432793176699021412286014640126865265859823982719857310203852475645831247179782673101723035985442445244074622197377745457115084833192321981464161578443902428723174168621086386832342895729421651301319926040175829829556982580750894053779235789983344578954443567305524473727827375601582809379697998717825351747588920562198081383878256522193099189587298394562500708586086331575261122532469301658965007855076363006528874011065604566363767495514745913779508825437087883134642284609598383961502574177019512587899281565254101163219654271848421156602010212073072569059115364277968105428018229120983228100181116701495924273716625317505588613923683205168441064028140613313206707581980258651335635083453561327376216310340144604596561175604020483463175462971699426474842944928997986943294053611612669171371663803341647483816015644098944180331559741963505434084534314721311806387421007379859273211635957802129634611350643416469594476903160265584046848201493148190822788609999451167141934143317167450739195071667903383108838095450675896040785420375739073019198491106437081637937953892239344362610039247681765478730805615053553431255156145640776862506679443754175221499286824506744495220428733962610648099237628750050195537063230043347703847167397842794426812944057537740260875445549692039160445875487194546183224)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25962603507745050016921226989840485,38182550829014212899740330624904596596528718680987819460979454996316361426459617202364355015051313491509648664915,312791456391284432074672825155813222613009106270734320436305341547438013325616418383874159994282930678848443052567037,1408687486448463342398057657562573336758095250768245603610650203452582025313516122057176247818440793287935148403580481709857810000383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2596439419684747038510506097883069930086423836950977169688793882427266527451053035421120726315438589882459259727623843636189698953149297186070546971394400742370892434794521799590350154099403910393425076391686433201147866648248276994813459992562170962349679285560399110335982152133688687237996284617718512405129036743179032976841972637121807685111110412378675872486618548903451614217837145672918540055268969941239710533296587964572106486654886569037314646192798132947582069606126387249537250446444506596702786617812601422736293439728718785888986206437855968608002132258349761524825887387982366360723153936549714914180591801964331557277847443496857157862234732197767376567390359640892563324391528234559137305279462988409684370480442780175097959761244761029302133887706026706894349839744379622076594265574821058676035415875058587339443496617990141451818412149515216658266171615375975464681580003200592856206682265381356253972073501527558899194665779499221892294690004641506926267175716232815480215331702256476161310700226859290616862899954239478548675558492450060082815016089969138890516426595725009988087414169915208683693006409903796543136403920009648463786895975393051102504240415303205407081409485185820615787213939262581285054689864505623085060737078095322667391322849481893948775446467940871034239456498796195992209308884178085287633646995680988659902962661980409307255671315347808048689651154068733997597340516257507692954981065385479010982096690004136117038660704997775904318478613781441602281713410968789532317993710313448414943455987300776775424564298047045530157626556337937266762866138284257583831033109949438818303941943687908622487860594414776894156497813181905856081958745728867558200043125033684177809981103864191503964456651887526270652912233063953702780041524553234465832792575660283667832442025285979594235042326835749754290149191210013218820364818662711090759687160239137512472611160162035312897349271449792308410628598927445207860775965274726041726111356017437184034010100199165949260003853969797820570722768369311199574367224088833346707317800046551540498607814181081457851152236498558047547939364276970770128136386034408750338030727808840653010067169933923674914658698438051027117147984470777468554002096359060668114322231991104004446979328245138347831897599234973114533840260893476926098468743882171713027406562400494678656057256200531614020033563804574995392995739563427238678103958416498115853236266920084970518463884940468377059016790679600087924208749292744173044139359421990278483192049565041353305350978971095646832839672657311949700934728426610089183388344672963732521730030080237082794807191978797626354276654374099040529786085239756484278201553850900255231116020950560976010293547571458992142698023913973068723659615079239221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4599945386498047025108113586667706170353206015543680327088713016091979584429379951594232202648530796955121918137317042708,334986307721145343909444280301251209749,69453588600573953107259872470188285437042029563933329049822404410371660764174954929153199748816153208,40891873363220765035453339414571641,980516218044207988565208050298,40242836246231619959596417774168699,38182514128550852534415197751371445877044298746183525042354471543387496921520346110575440149542026948016504679037,625545331550389955686970627661356851798679753560948264438510713887308377215038086955417285907834172427272097343056510,3722383904491949172892689173319945569367677237340576689478214555626266298121446027548398740353790146633561623077574519426,69453588600578926522127135218213500342529621854422433920152589459762669139760923307356138965347445379,44047383257641707013278517561597941415347557712792835943876963780761831059799245124504100643845286793731785330619174071937671,625545030881890910808221574367743626630274533675717718249878844028638837799139877738819554483910804577401618479295112,1344043685027425828068081483323439721341029977859041962,2444758685671766994305384023985610399951533,38182514128550852534415197751371445877044298746183525042354444604989317638317756400943806913473230421910597249711,568963797815975158644886902781391150403531713184972041461877352205799242520897376870756724551640626080432,568963797815901823857587263986478155815771759050324261193674483964500646295086483860205779321969411467953,670519418897289239574988980171868136772216545452599986,312791155741088583961929299979234884624746895328735437146967610204072490093099060437343002250326317295668408558398131,568963797815901823854672875275782434300248306187741831576145761361531867650974231869820400986825936710324,334955235183481624156906256048972088789054828097702480202602848365727116100052159868623719984267475637095440727517877,40888090232358596698841095709103038182257669445520322290356793013394423352057148421462856443392025834603960969910,2743953286623081465093376049553179351359937151776378717819722533812036535091627293645759680712487921441051436823349406391,2743953286623081465093376049553179351359937151776378717819722533812036534360787119551019551936278969596029626531023268537,2743953286623081465093376049553179351359937151776378717819722533812036535091627293645759680712487921441051441222469659322,334955235183481624156906256048972088789054828097702480202602848407635676398047565763565279509631376148880418651876028,4610032300084324000586912156365215275072478579078109954047150724252893361064459380188650858838007352998192836142224747197,289791906470745566143690815281185598142,40891873363218994148022263297616575,29856964820279729855037263085742784,2743953286623081465093376049553179351359937151776378717819722533812036535091627293645759680712487921441051436823080970945,34888101789465955160890588653890242,40891843652655542505694842486270659,2743953286623081465093376049553179351359937151776378717819722533934642170883076082237557755912481319992772500809486281412,3712319154985114579254540716010378541437741132020106515659185476063708379669901237004966635210443154885527607470098328261,3046582858290833458483874054482432082782884993741378540170588382206828713455382043739183514947061012583582554794271812295,5376637732641374988141012392884375051360145010871798002385355705910118680245144841765926391856429318956695875611625892552,3479275619725248328994404160306048305324993226,360820050377098394852156813496392093046720986554874013577550511659546150736430911846772487478677455077286128007586103685474790091,360820050377098394852156813496392093046720986554874013577550511667774075723432641193253101882337232704049895271421867215374363340,94535326080625659556565471303865610212219346933507105176737769266286762176565377132157522283332322438084637522093072461268308639360883993295,11264984700143901770438689947989626683164294455438664784566362455274531538,45615424234137910729787792283437562045080648319442941483478214505450709768322613144026873368522751418299983610889529588820691,30411318517638058633253197545557021011457975353508712465811664305156821718399089582822673017060075246987531824467324851825364,22478465324016283362044936597939645246340605147352094456379166999800516569301314774463366972293368139099397617439385969601237,1408582107127341937743516296721030183935442112026373542980620862976488624668323163012385685002359526248432825671782532662651412146987438935485142,360820050377098394852156813496392093046720986554874013577550511659546150785476759119387552002902000306898610477028107970809014999,30411136949499266549467920294332897724281461342924374044789428633070733260925673750274968982538790398993631337652460135230174,337644682622688423273093164504631356127,40891873363220765341768491141442272,76360514105272211387500395981534822549490286153942410668535587083404869496428050633950921146751759967347579923169,312791155741088583961929299979234884624746895328735437146967610204072490093099071735781045655111520718312366156131120,20991059131031532993055937595740198612304463458812164537069070878310637522977731666365383493805034934364700383365674389580599,334955235183481624156906256048972088789054828097702480202602848365727116100052159868867148524472885190878869040769896,1921983935365441807631302846595244159511402,238974214209679773093339783919791734985549435390897699239004045722795600282785666946323733073012011408030356755439028931154520941,8238815992434152771529924543057363467365650075593971306210482949487938959060138760393513609437918925913434991,66264578250501343619952,67492380610020579504373141857211677681468347106057210445017969979102121431832719432277207889771271842016511765363,199035856799248113739060873152454400542996715255395739485940574902656723952005823568254303188998014112000613054345083493833354102,303958660165636371364708911161829049453628200045058766560792616692693551470666499933436773846593769466387989845243947850148195320,505888240891755278201459695236786703573147901518245414489436724515417526919557403100331593542559420798556290939006382651378639192869764077196781223102079141594511027199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3258417082517974843314356247511618656319057807505485167882092847379320294784591661525928340499282318646823698915696627737545348069186844858319684189144630728529674686710111883903981264986955884884024661041657760303318658111749654853223762576031752260037582378755016987623972639181862703045118962699656080373796602737643290793688804653515938746464246700551146549036408845357310999152706282140062231353362614374013332740872645820063102896684087222763681233470366430014683299069253884010425724045047560146135755913819270477390531602983494164943440153098773786501762262720499025498025652072033329200679233933130721501070084079666679224860063215677882948017775025004541562287262501563066998539731484541735736437201050044295146750485476482983409098683732250687058088321883310381779797273322028467716495627224712662197472741370271429014339361111994949387913198419785764607595449346019029926351440189604519477052391703518511168797381692694380185215921127052610915597640483345177380609196496393879154964282705138709129667851105770985174960846820013792293816756260826944857713412120381557680550338970613025654131753845676263890436675128674654333313659639009358970248338095685539336023518756173197248680466350891652669964829269104018996472348125555480389564587456325512646216765460260323008706293793733171393519008186748885875172866493504145068709390310556723879509010286963981593581401274186821828503452052659320939200793911939236992936958082029851299092503897006731348301423908054680485759883561830696035918708088982471870811295410458044264223881048942525424741319707899972697969684976418629334591299833198130644717618005043200110365943136417808542452479975292639509653403126281003150120383557747003578731999826614517199247082707736261124450251904528475977895656693960360827329234559307096098157069033159446619483512222833376526383391660012552235687145500901405809216677515881031764787856181908989424799656199203221094736103880283787817882552365091974732246198924402542986797062074197322086892725380293542606512322287871517726052052554735890826066392617821717102192675663081746466503859342826021763307566668668152768849979931437043953189541015361775691236545352824375521865790247513721039939178128094237935823985454300528111950665207634247695798312574692940325818733979089351065523924851351506778510552861475604834223322502027963072924375267432396688984051147373946446129274232122706738216780968474130887175605267848633898609093410066057253141104025893552621440368981655410743544337469951335217750552699822128037974088719478715418430054844890788683592716051732856023857687557930304546191971312951505727164683014792653187565802931712766999868540379194731326403710755211272376011324685668132336079087253928562461738357123594346116584758672887613895781139354504637800974032477604947309277878035481832912168276683862465909519775731313783148292786764830873696539512536633112365799179001584365121201746075162053096467932342656133623490364974967233097266102703385919550618716927700179792508208862753733696847576434596442110938139620057332508910431223874115031068589993072008407295496042108817791123944)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [312791155741088583961929299979234884624746895328735437146967610204072490093099071735862195100566755966092550862908571,454392566466302389269127096352532418135702787761300865414821112747346960219903079536744903881836350901582422985518240,568963797815975158644887139923589908427099940658349339254712635702727837752772529679888772757730128670021,76360514105272211387500395981109915604171886237334328136219226214759561265338525320649776859119010200041019256187,122767925149711262755541851055627645161383773228506051574602652433734487526935600516472552206872194448,575683852328296263029077738880454961599134414998442713305041954726545143324297031458830859959901878332825,5890273409660319600678945135510865839192181646764476470198963389622519320320646211636133710534789560170294774,171958756401410318279884934721280036137340028021431084670452891267723282530017184364181328446024642092024724510794507175552200186,44046092154866743001376729796988895979147597024204354101087591506718921545185387491383336859207327082909258594868747070189055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3385715023763448443065760416618989479608715579568323927966645438560944649921650785303484894984268413269318187705170432462431343898871330612639757560450258152488951876740073593707844667148314240179105435281411620101354860877157686485668511674945643362575445725790339022171159927712103673148339155481183750047563412331754236172275372657123738780917717219380402372079312018249735446721570132447318699276257026143768493204838171699281715338293811814850289205881798276776505863016942869428156516247433592281624541833292311872875234417636466640713953751137935697129014950590636893893944898750534461236082827866203660905801219036383640914397936566637689963082668989512229881763736101228420123725844205995214570557731146580326501390854694929332266075156735190864121863445874013677274521244867429461782306144733860684507040932271355819626545173552574629480051748059525144646084895921828092657047031837672653370334374151271887522811533897852343613885761986547992847415153582936580244937036714822424938749568283106965102563008305001952319571861803002689812238175771808092356892562962203163936513936828764315710784717604450192920122021797180278416873560951548562898081275613823940694505389214308167836067627924994318678349362850150123261828136923436103983267852281648580694702116795639158839120260085279256538826935440123995734367771755239364910081421365780363513770932707601176983167135391241743031244143418534577778760719173182298872395119846427359039094871277664300902433954877018565342151768256160662480614250554931920540484869797417528952777804385218924396339403976340693493103811229657585145951763060461829690963066311648304337993024403310140873278551304905921566210583704423686372056527131988895780094972046194466615421543715993324977208915743551264626518381685708776210941079167921755133885205246934299290079946463970024041181992933148749853483151564461850199241853370003096439092987386693944240620082268611691149498663239973021846881773779544543298883571124266625536217051753150658481258223735126348681667324629066809220996821728105756202973528559832715185045741673717279302614635710096602266705300747761650680845961421527279184154280917787873218051034510749279170205854089278235576814147604134338677568537621909164864488257044834145638885342241508648578709013061463782217916971912793795720575138984019131100920715207949151158513765407056784085732113968461636585206009009438641064449501941795940597861408396834037416304487480478279873080668253304020663576205524654362250825123061655475691647445023017542931129459138237337108054277553255046261036685577109319344883821518181169073488510504719825435332940051022265847065590411653328679305976038614570276445478907766030639434197164138986331581059196764087986728204950550683649079308494670541780099047865914008725087640167254570965260322646589443268)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [75759250501384472633430338374173739640628457944530347157876386417365557182462928678896489103811374177719318326824,341866253639944387774596282480907811919618371747999931476971171727352953187932801698462831165123624849232109201220699203458674268,568963797815975158644886902781391150403531713184972041461877352205799242520897376870756724551640626081414,620619780107341599813061331961729205515763340524549162998219027360111115026042276527241680129730079189238531148066439,2582562669242649678239881768917104334675130673672063713751805100627706777101747104526710280706206646341330081508180995751,2582562669242649678239881768908954201416131276604656087766434707568864979843802347133897996017663885414571419196985552552,2582562669242649678239881768904880129463469715125830384626123059789802599082573083911644316115053648100421252224915713705,38182514128554680323515753917086442188713590368223593418371970896998909972982969453321888634490019421458826112682,315254232085284384550766817493768762647364845156004434516462748087615868554074844272946606497937256522654615941000875,315254232085284384550766817494763712669609522421670766685787873983201969834347420623228726145937882596980686302850732,38182550829014213366999732864019632134172727800969001695176179072409857022153695261710558152711366244185407598253,38182550829014212899740331123259987032000093349689528732054940200526231089887887559457846395044965150988563492526,76360477402574574240143222333208358629285029663738662574520225318764742820696198618352409659121017781968617713329,610769278558242982470815523530958392570930095287529333016170541406044158376967714864958362817257089233431734775819954,5568289090780637766386785955687580142218419598800456754924905065970196468370884793679047183036492243339829298726818655982,2562385147831162818449655996457207319823095616422796574986792591920062314946846816506132831122477473116391342609421938446,87771913553183071965581815421745703315733062334214652591790322731175239539745585744896341374503333657,41731720415032274118442014897894968957539796228021165081370567527257896839449809100853074083212121714083724727210242568466206,625545331550389955686703629281864795258316888279821980911615784379921281809319288207247462137725776545535195240050463,5568289091081287930877650387424051623928066572472954457720250316392210662817022086725020327410536029976754568735307706149,610769278558242982470815523530958392696911888377729353637015773095496602121325458181175296492186940634041219824070438,620619780107341599813061331961231882279353553882393780750072206520010658875244928809801216152836919692225997772533543,312791155741088583961929299979234884624746895328735437146967610204072490093099071735131929314795711852186992805785386,736945473765098159226505918404218750512810996825246756277148152304259399171776531324761387323603139276644,233962301564954213651421275944488284071,736945473765098166189213583081382949623892890799337479817841169995938158049268619526254039475457590669255,736945473765098159226505770179488355787458410619763630311146236621497897279037125985237956592290360307658,6037057321083684140755390098789449850571139414702439563191737989356429872939781150973751502193776892808638454,1824633294542408497295034089904142083552678745038081688969015602560026110575650872162783739095229253114185636513512777980124269228031]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 77887755656863493836368484326904989766051073384531731756711814769326643925806049484140572753572881291553711551507091907912637648439205228763712043360658401938569573820022124542484213622706756649674837786844909808796344344291932035518709090706493781946210423164395388012255953391807540513148523206169816863995003585258135843744404546839773292409719823729078676404886449661267715175564399271455534151221005664089041381507837267921419900769370128048322793991689005375138804209582343583147902875258905384321125402322592711327003834855621181587540261222630914794796808329036836413910676706344185678110521848852397626714396551601607735191992481439007960019356695546854221029535451362626528185203027382957940816926736176133128141233633728565104447796575532537339796339131349966210500101973953049181844545713127428844901804685549320519667908168099313542191761008266998986735852666319597819920612250929923685766139218696863324875495644076680077000241976770837220799921926248712221004220511954372596722353499274818345484127991535383365255005657180805323197051027626188495074730043266314663385170931855112157845565694368767934403658309407823863412614895861480607032736734579944637085129793331323567485660344992317579379133000103804013496855930438417550555165811311662831119752369750566883975207559899072801958696051284437289726153617850531935216058600901831237578255251517986564406381157483324517689972608428960875950008104362932639153882026675608125339937402195934168750389569504823891656165413863192480223805461732599842378686765431349565394755746308784379677451268386496065460242609665371249446939260479028557709908663837870039520437308795144414463020960521137707045573552103223752583219590510606549472265438154356051981710980373105095235189888274000237770376941717201987003519577971583970138345228756002151308266087983870977941167395228445159914068556140550396754782537410226796583058761532530220654195391677553293862602045185511681131896054352725485628124982926419972780416084382980290458059481504002506665582004558952464081066890804938136051345000461231085171899588424266340162367336679640172766315810102711615936113620662261583783473598756126926819514406179836056125028708088265040137046288877404613659840802067862459161983120245677300379738799956367970960708074458122685239835381517566607851502151305284223174005537680838036240884494791696193238917531945637799605789185546407680393892865915494165257713516296687789319346109703275321626434537195563851131343415186694326674985901454507539101997442769939777988410235924247267877046918303742652855453599026477066658620861742460992824003660271953525168385661292619845592027126463695824192102966023818724860307634646919467422852179893511186278924220605897074304063366005565408322592131909533972053263182453250447261891088844936586670973092593635339023026008804626769191604973320336200123563069132498973147160050815057871717639188048216448479115191782812)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [289791906777763158809924283651164090398,312791155741088583961929299979234884624746895328735437146967487598435967893442823795593642835762968086657774106292256,568963797815901823855644357952053668721284069670123444494196793628519911541959518641334826830674700382241,38182514128550852534415197751371445877044298746183525042354429638480953111992531877002863135351780732486736261168,4599945386498047013908569389709618159616093368402739284287203005627514394108275913432918362195699494540042233764680675383,610769278558242982471015772315575917182751746518449262293729956720049261998936529636331656797411219944237474808705189,5084117238639342417026391953779730304872691847219004898755006220502696482110583772282927766200770392946755143549417795758,334985658634514376574805911455626178863,20991059131031983986742506299562477532154686650146109395411858360607432764987701930157394268401048743021391701112115702116656,2562385147830997679816124825429892174845926567437957695584050447723579060944954664415089705138688309312900214413846491446,312791155741088583961929299979234884624746895439203820261724908169382209588007161183482590404103912708958762335056183,568963797815975166602241129206453168084216188755220931875795902803521659491270601161992888805845392011576,2562385147830997679816124825429892174845926566533000701107958662791761842496600122184911736952390736128382021177876525370,568963797815901823857586967547873758208546886791560463283690702502466884321864521065352040162065354174779,568963797815975158644887199209139597932991997526693663702921456576959986560741317882171784809252504318268,5124467356060794516987663682187239944669152365629457850798244337757145690443351645888761602967223713815398117020300063037,69453588600573953107600775237073904938813057166113751730405928426357179402141951872481204692119040318,69453588600577931875654315644929189578033328212742233007850994764327788211807136988362113898596380991,2562385147830997679816124825429892174845926566533000701107957658406417381998697693254918802785558382584048088341939335488,5084119701715686570271008768652115244999324964715926466870867245336698197346765143066046074157604059565352054559715995969,625545030881890912995939558539068825994676510349093596209265983850089806643639336842608490116126309874615077700743490,5084119701715686570271008768652115243238759049055225931640583566648762520123776117337988830034853487383340526771604926787,312791155741088583961929299979234884624746895328735437146967830883430374781094670021246650062604446549215046103314756,2562385147830997679816124825429892174845926567437957695584050447723579060944954664413760071494711320406587928408540426565,5406898473400205948176042695681285346762446250631515465426339995612405271541727748181354256082826646780375242082254696774,661253098997373405133592056878286390612371418931244460421549653119636999431049544811175627260016868084626847151796552,646477346673725475428987416840732535435466516704819917921069043093044853766738090831895277414435024719324361655431497,656327848222824095232057176865768438886736451522436279588056116444106284209612393484748843978156253629526018653008202,636626845124626855625917656815696631984196581887203556254081969741983423323863788179041710850713795809122704657854795,5084119701715686570271008768652113752301114900771351599129324589815358305987410186378341432296243726434771910007636209996,610769278558242982470815523530958331862527213233495866782985953171078325801753994485598323698119284892672822113055053,79967838809715181610922052839677606317789027059354764938926114780786641665892068665581961005007599886457588789582,2562385147830997679816124825429892174845926566533000701107958261081776696001881435910571237965080468386138362539594068303,620619780107341603640916986545377234481522528175432669951233559269538231008532641707720835621892987896451951090577744,625545331550389955686703629281867162945325694247593678506717692182882440927025796279752809586399225108286533642858833,199481797840020813060228433073028405315825933457973826191392593910178926820858335969991665082837649911379523477047365986591830819649869689170,69453588600573953107363633038315881370585583788815958895122431497761947526989142740432998602616451411,4660951431707867741017480194259209701787634124289981084271780961728631971678775853986012309946899271080063316,249136131856178878809599713446283443836262018142773015332122000475797427697643341498453434149846567932365560187180945752123879765,5124467356060794516987663682187239944608443962747403817332011153168910724610776432168382242928104576011057358107637297494,171958756401410318279095865916798375496399506907450095562558579815755122501251866224994855041602913596467103543187757040339628375,656327848222824095232057176865768438886736451522436279588056116444106284209612393484748843978156253755635605654581592,11539956796951374457588558508772657496608806998719129049894747224888520773506515321838120098715738148542387525462687161806204499159789913,20991059131031532993053694569921676696337830433038341743476397365590113013733975167199332401873343982825144713504324107481434,312791155741088583961929299979234884624746895439203820261724908169382209588007161183320241995591870798187391587823963,4660951431707867741027427387532705991791693836333135831562964255637406931256340047151208705786465096826990940,7692762861369857343527343537096306087123192683060613560225894005405998790199161760558752690260451726300591084147389713444794205756328993175455773021,38182514128550852534602628438543315036075498030397563463504963723948809103546687816440665263201239467666872316254,25453217183572402387599089365007838516521404944805533266936076891413829235351189143093569551186238510930002585401947070771551,312791155741088583961929299979234884624746895328735437146967830883430374781094670021246560930921618001835253366370656,38182514128550852534415197751371445877044298759668435090542591329270289256348530417816444667335444815198835290465,620619780107341603640750100324540224621495438348055818644063218821726036509180621983052469075240552375198590305415522,5084119701715686570274836457420485018543740433826740148877987145019921218654359444279546051442226074271496190086130807139,5366550819055098001462668958618738286226044597618558848038360943166478607092904448649375644812600913924144920313022493028,651402597448274785330522296853250487161101484113628098754562579768575568988175242158322060696295639300534777155793253,38182514128550852534415197751371445877044298746183525042354429638480953111992531795932648261072894459096529482087,453161253772665061793743376349402930204294045909098820206447728620369187869139442376725511132326389895278136836338024,2562385147830997679816124825429892174845926566533000701107960470597061633860570893020441671415128982276271197599773602153,620620080775840645785035250079603911505929509766016035733323133534841104606612073335396981095126103255773619362574698,45615424231674984582240550548992644298858120932112770053135708803954107027988093759356948608690061626113877290211962121204075,69453588600577931875654315644929189578033328212742233007850994764327788211807136988362113898596381036,45615444409196395977398475078658110331363548079656252797298700794064133862419484189111551320572373762996891671973116011196781,620620080775840645785035250079603729402952944737480346555094997951611685188798749253119852033288546363016202265145710,38674336559377374348289406599178015384581914858747922851639754954502085562338615933378760768645123526417447633780254913442159,5527941436435529788316165508989588195249275799935144458326727134171386125549814698952617518593272615626579252618536792432,4660951431707867741017480194259209701787634124289981084271780961728631971678775853986012309856822880486142321,625545331550389955686970664329497063209919107295903618922243358134655658765403507434278877028230175080219551427834226,352696994632603820068235678191285402509309549810608925954980747263214252545364608571470984198091064927805552307062965325390786931,44045416305798143902851173522508800420742307929061769235540833943820077602958086083057326552119283584543333608328847226417524,4660951431707867741017480194259209701787634124289981084271780961728631971678775834178971681380814872694075765,38182514128550852534415197751371445877044298759668435090542591329270289256348530417836251707964010899597221278070,312791155741088583963264479306874027308536915154493463861866294096402984011762784615878159974323047895934856687890807,173312846941681960256644014126573479682738141506642057699625886689035868254658451656429356530203120429807692294713642204428087672,173312846941681961609459626091139115149948527232645085191614260200051322552257605526120910468406532523432893159671620030211142009,76360514105272211387500395981109863729315907919678778376417942322576843000385395113677087182121374654958940565882,171958756401410318279095865916798375496399506907450095562558579815755122501251866224905630278084685660038435032106059513372717435,312791155741088583961929299979234884624746895328735437146967487598435967893442825125146236406127149898369416766271868,312791155741088583961929299979234884624746895439203820261724908184348717952533486408249831131443025782467547573105021,38182514128550852534415197751371445877044298746183525042354444604989317638317757131110552644933491795798742118782,829308994003766068212833548499589262107778296724264570198848784132917786738826202158630398024882579230088117694683805611663129067263671989809535,171958756401410318279095865916798375496399506907450095562558620260613445170359605026647241370910221901981658856852318695981166976,4660951431707867741040359491603574894510089890847555550587276280478990804402652267412657347915455755578356097,75759250501384472933803515299701787515692206529623334472560339240061594745622306536356273061882427887040489173378,4660951431707867741017480194259209701787634124289981084271780961728631971678775923320326506943051644119658883,2562385147830997679816124825429892174845926566533000701107957658406387448982236102538220551474066240779339996896937750916,171958756401410318279095865916798375496399506907450095562558579815755725274663956811282227175306176511855057483569534194350666117,38182514128550852534415197751371445877044298746183525042354429638480953111992532201521416793778507515642756837766,4660951431707867741017480194259209701787634124289981084271780961728631971678775834178971681290723088668930439,2562385147830997679816124825429892174845926566533000701107958662791761842131224712852186007401469527949311266263893389704,2743953286623081465093376049553179351359937151776378717819722534155336495276039401179610225902051526785928925929300668809,5084119701715686570271008768652114745854814236386529742792102235239687453835050106269892029531757456419502755325566628234,5295942423951159094714264918759280930287341704845884767609397601018223442057118592544045517127857611798256404110636069259,44045416305798143902851173522508800420742307929061769235540833942815692234555268447081972259250961996807557205391050901926284,312791155741088583961929299979234884624746895439203820261724908169382209588007161183239122260697578399533801775673741,5084119701715686570270188549630321614799184441796108957264061591741293652692202914444090021313474639942054130166379164046,4660951431708335000429169179331833849158658435267223207446939892982205273629112643131795116991088703765066127,4660951431707867741027428419686731676524207155794260086208068009356273007821410390420037450589995506920960400,38182514128550852534415197751371445877044298746183525042354471543387496921520345461577946913945705565897887953297,620619780107341598445929467911898416407679656597447046798085855911747471927318383380006900967981856170675038326993298,38182514128554680323515763864218903519743167377482622290196106722402614860298153047434527269003480274305745531283,38182514128550852534578183509139814375961310325957003671222096207773215788869060530349720967618537861183319421332,5124467356060794516987663682187239944669189419098013791980779880472348470573864692283854607947716340242280649221784842645,610769278558242982470648637313105807811406169167728978077574917959673413589328102517015085282116616173337756139893142,679722789401933317264347938416615502715831508941150781368819059032888305266706186001270136414182616618562886274494871,13986970175624032389608761938885146706676045626550201334433600353509144202984748658914226357761212263269611054930981064675630622225951173164709032344,171958756401410318279095865916798375496399506907450095562558782030167078093514856301357535229510219955707846350448845805664186777,312791155741088583961929299979234884624746895328735437146967610204072490093099066418868983282448483394714705288343963,312791155741119941210241056088772316557393315763113407948217201729626126395642665085368834781565324261095455429079453,312791155741088583961929299979234884624746895328735437146967830883430374781094670020191855819654071039581986612162979,29858014610358743508155894381064612,315254232085284384550766817493271439418365752225037288775424470288071438505886775574107138619569382402148522862424485,2562385147830997679816124825429892174845926566533000701107958662791761842496912343508056378580620828276550641478535328167,55467842586218553377578991253971242448205906709143172047707655364666376979968637638505311703024770151035632202153,45037020436504928453315549184129435684941603490335392230720352497716956182697525558684060270410267622283968803066359700369837,9266303372397704808731573518468980788317905867991258497470205402953237576636873476163127018088029635850908079,22150609870393824390177563850617266,2754040200209358451771720151363656689271367952032281255400784215311593435141593198755075719581255423224996933678693200355,7099033812664110182216780634955377845506967336823228888826815897460201908946358070491367920292274352954225256435370229044898646991994668603753334113853828608511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4647866384210149029847050629903591044477015237512610889190299944835495088747841979322455041466618245886566646052578914642342216896534930337591572427547138078599188870933141215339081992556674352631328556979457248485434119613461859469192987181159844874478281576868088698202219586923566801922530153637009165828254195479810106911836962649696919689804163859731406108992522743958106443283257607786991154226216778102625355728982480251892471184539163844982560932793917332274169212879776487594718771892714698098491469882522745699041031419718726911881581126683832541540850702273670533669417024165507785389529922281040468326061277073324783758958973237941276904746187821394671096951631586277903698412490873638361672794074763400820476114432089791381936901968900990815443530789742029141190391389513257792239167146662467141133514424474254656785441188248555615098811084478287587600031615218922939507169421891083055698783547773745252934607895605212146196355853788658259247733656945881364805782667316240779657341600009226034881477387050573459203283357808083774995354568627540688563388922987151068880873777788811325862981666538399441559777927695768091355814850873156141095313265702090608033314893527245558431732401627036032898241104770406207487761181822847694445606645189592699230842769180864072812582890574406487730416167963831186029394742051387538225056116971816038838015922357165606817240392398853127203995563039665533997007349428484114914277391209728559601785384295041228800015247894493294365040298353749070673310880925066436153727258261098876888840936285523684469171787608508945735190270607518098705828008564626031512465279599302430494165477327577148631182834691011468862818953227453396598390305900301517115073898690009165010371416566487350282688554455050960757818253565932009573758160068002531862708868104305714863501612698960119631935111791460352672012504066747187628468845821831630362260558935360046323197182731628731213774386920408961450728035787862659000147663887224816812049429213259693277789825093531938602855503006486210502049022652482384290263482872097701091990964106907589373325516086039799874461005278057198216319585980963510766890688432068669704276683761076139193336168332837873006120346839245678268090718480462469538124446381443563410437568077255440766236483250098210955669459521976781284297288761930845179592621405868417197515049951249079682057901317174538658218198741192687464400055481646116470033005098233329234362395274267511482553008144080717486622617965260491646303741630952805487878009161780329427198804651272105421052932697746092760890459503964284840035991321529087881210611822459079177761498977221183181558720997552494741769323064334291808417163248970369148552108586439626326372633442571228970340228471084572918078284656142418208730954021379157027703843319358809133259320256048531856905920563381602692368092475880599970466621758509667084565198778275616658095116415804962414711661776073413020725548069410240927816588174449942663624213097344001532631437556943789713373871649175513333159001753302339782793912705438730510936496722919783716170085097900401375969378454424459995657909150285560731034208895023891362446524944323796832404789337032551766274251962465202842065644008155446237367231612991706923110281551654638547326383695798667285922219326584239409490916653145837)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [21156353386435786329279739512844763535694768694597412382853123792670607422698471493498246442974604620831987949670132879569566,5084117238639342385668598431418267415041600010424275745027759621389022799338443854483973328882385931802877513683118961442,679722789401933321092136957481393878144891871659129468017368341317570581084080328740848174852783970780314019603526435,233962301564954213651421260540050715429,233962301555014425119827921705714103148,2528846719794584562253793620857527747962686371839398373507989312547362805145951825773481965308776564448214136497916876161684217115504,74648409204485000419346802059039975123614045748855377973235699092715521544549330205555262312365011962,4660951431707867741033893803863024611729802191754362270397757878870954671100784142506414004502464167659287551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 28737634412117826367286038570484096212670603857187067026819108599254030859905803201611997087466853792094585383992050879605331804244329781379086580515134473397721909775434691819826465546232331111727701496712652912166379916622703321644170789685833911989935735499007548302678163602790099356547229984101808290229774165279022319152845718728373576924480948604873359193488123057311717795068782851864064992166603373836412485673904554860680524107939631612003333958059642532446873210802239846904140645101869570394395168630176427270726091987719489689148356885910569613618856457133408654624109611774034865833647024846859970052080156099965066752109758157819240366414672567666643167361826652805970551388777998445409955513327695151558076002745919179230167711752376787062110574552766655225361430378161759899974443552676431362717628835906403826513015896642589444876954213363806406370994171969714985485798480267927700428273960835147617723611104175013794032577575107937752885365553912214134634562243459832770838547256547756530594750502761039218876138184766457546962853092492231273650295189824341149786936168998067158345223103351776815276172800927408613891826290447451138541378674652114232097474117140268109053379586974171819815997173121011320848486397046285935338754947455141444046680529920010668081477421182499819987571741398769841794864583411856000134522694577151594210511507555061355004563435298336159179732333168041861406366977359250027411035669259044471785311589909439522278191387096251178704137398334057692801526973915241572439734542986196673533778854638420706233177998702132559560202881834904070349184173894548329484683669385873121798901880329238096025366730711482127741056513860541296756266326698377559664556850826227200444804640826416271081081195289519584077912729467845283228184516541954133603240610856993244421748972658448139259858577348605052005191785681926057286638358775386923146016468364974584920805121748894419945909868774532512937241781547482828499583534248906251986080812874924102383187310976987590956248961132609675912701597055137374587114038298127892894255100393570205396566592879900983482573657405351901998893429656059301016991957066179956635628824494917026674388071928223696454257516969052523537097851234472045499147635293897726848735809516876754124243448385174853456592241273252619427006782587469833035945451327918315165483837553224364121440194881776888149328256780157919589900025542633448187931070804130801737747540307916842430466921921285151255642849334570197147990726258220876356504896044019200992475500802432089419741399666399181545741792665665824621025430591019257371532188695047394990637485030960605708209128485462332189169992265916503957355344328216914667477218562001310190912252534456417200175058435239211439352095411991535368922631999619538830814801930411792957066845588332164882040793994103437139097199850004696012115067541590117741)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1408686132440353327342353333590412292066504760585831182848479885850646217073342512032571346568304327138442972788144512721430660625422,312791155741088583961929299979234884624746895328735437146967487598436698733524351761492852341475540404316602305197146,38182514128550852534415197751371445877044298746183525042354429638481042325869671602456817745692690239102809912411,312791155741088583961929299979234884624746895328735437146967487598435967893350257021364076132523695382506309979059292,312791155741088583961929299979234884624746895328735437146967487598436698733524351761492852341475540404321001425450077,4660951431707867741017480194259209701787634124289981084271780961728642862044637646784279509972252224036910175,2562385147830997679816124825429892174846000677088946669448719863393929583077943679042927327395791420114139483609294287968,38182514128550852534415197751371445877044298746183525042354471547041340321275566544016343109593202024080734270561,94535326080631752096784335779462143306915078881608251885216732428418614825959314174089398642524390759089115560171405059760527452721205326947,312791155741088583961929299979234884624746895328735437146967487598436698733524351761492852341475540404316602036761701,38182514128550852534415197751371445877044298746183525042354429638481042325869671845885357951102244022531123164262,233962301891770384022761670716879844457,69453588600573953107504436218828457864220646106586523391072007799115366452861123162586620968258614534,65538393181152750258769088032318356200443131673990404858854956350210014973987410269198853690092162867224801031433,2562385147830997679816124825429892174845926566533000701107960470719667266729016406933817910955923183543180459117239186736,2562385147830997679816124825429892174845926566533000701107957658406393436025031484185631575646352211578257959169395111217,2562385147830997679816124825429892174845926566533000701107957658406393436025031625744425767360229315427554301436688971058,38182514128550852534415197751371445877044298759668435090542591329270289256348530417816444667335354723414810146263,171958756401421400545194657341838127572360585263082854430254488801520516171193044216776941603211897457851094140355179882295178713,312791155741119941210241162026082916659118244430107388342951637084479490597218096145913155700986982878133777449727451,22313201331818721212306957770931452486383503976611024151558004798169601847661532953073429788988389062383119167405270625269216,312791155741088583961929299979234884624746895328735437146967610204072490182312943559568052334874092125395984289215970,4660951431707867741031407551931392970843226077913539262717874535691997378422290610963728491416598083971167715,38182514128550852534415197751371445877044298746183525042354429638481042325869671602456817745692816348689543050726,720721647579545221517075892259635478338721985270077745067870903073186877511119658203467963813647419203444883316019728449935872217178401057161243056079484392,4660951431707867741040359916562395068888324154479847668232037108505486847058172541246621978300768144217716201,165508440015946935281787727157571630575,38182514128550852534415197751371445877044298746183525042354429638481042325869673225089210999415832850944210613746,37971137020589300609477045115303411,315254232085284388378922991936351578978735118277473937313951206515403642886592174608803085538418634603700031611581940,315254232085284388378622598387572435664316902062528319018001750864749944416933647324624660236836450060840785837929973,38483182627598191940741679267825636170315430184728837940965383398741208725651405875958566234633164547351812093430,4660951431708335000429169665021288986724490874654025542448334631891742873719795944380473407846679325958059511,38182514128554680490401978731953759355755307280666651525107684927086636622651048733895707506117816226097334957560,38182514128554680490401978732318009773047631481464050632637094722082087904973324894130422332943860779573311550969,38182514128554680323515760879793832670210475514554724376370193864726131121338040093958331400423740835022290138618,38182514128554680690650763349903204015787826234838940531408954240574540729765159410529846695027511734740958950907,1707393809364013559165854200296287813938146584572582569644559446692181433063910820083239220858060914334771079258384527979550809667344341437363708,38182514128554680490401978732317883791254541281443429787405405269638343547230008677196747403092460170088263300605,38182514128554680490401978732378718175929685514930283817225329687914663118693704254169541470748201538485974316542,38182514128554680490401978732378592194136595314909662971993640235470918760950388037235866540896800929000926066175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2803504051246541657380930498844394112800093312674912233214328213990877233804144810945677903457691254044211992181232862044967618490111132240005116443572329950273317909194552643285376548439924618581251164622745954118518731661782249736153224311889878797881300976620537228495525879905634340035662016924639750545518493779316263936440308754082437247104124832644354479847348183150869982533605501987302331714957543696514974150248126502247532524014823808009763665942853045665546036837352686473411528508418098664042191857386233057358208902083451816197915684046862947040574175276297685034007979344046026717556629619900124329995686485068599733590008966686363548998837516065226479708142678023757695342176460576268955466048187618411072916629848308684008388947454584196952513667158340469765746117054482926211286736049986421050756670743225824208376252063225474229592395606655211440687234796385407204467433467223076412934531248410488281911261765991432946796660811941289583188132453428162697130151148036966823553542794247022353684791586374154178462764701257842250722848582201960814001162693686865924601070561356433122547727185866082957391619962183810539251034309847712529037859291573042987411018784825776194080268779331747331099594927657931586222332983722615644327907176114249335677633131921616767269467256856724789524890377027519922078501030231871074525328170068474165842533926283053455784659012286908129947562736948427433251517316849184346464192733645182057947243088253459694270221274708135260276618294717291302308451958997818750436396248000892249456216566231871932523064037781128317941428925932687044497045202629666262496849917251900786799199157721377189622054576252273858090620017879076310080410608967176380611077778721959032153434721039653448708872815118128258441629206387926141116716647475533499236166092451804894584793817076597352403652466196413719487927117968778072870418021686021562872420892137949228155966886659077321567706422801916534536063984889843624532475114398341009837295184217558524760818928004305471783918213811511802223317092669333401783444960441138213980110502589395595657025494182986861007653259228608854777302026259227250361048474560074343306037381475199627903639813862016990348505763606006678065576005478799807321327685733139740018741155209185353172684933993783605260544282870969942307396979279183115963299961632104460466791110553951647833120755701194415208651090528312664739096979729030152365437451353595298514593410322811669741320066985692828004094479632745368966511833859810560722296653487778177303460763078429755246426649249445972036515213640018458811810113118397903679191623773927160847501114295771791523974609513318315237559621221480015846203872976296799560288955368921715801845387930184481729420439651340209311166142458745688798001537284926621176615641271959186037104052529994818152182306318499619971052609000603333709017604499636556862542489851481959482702963411594477315791561219702979304551613356406423838004808184734744507912564995341606062478)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [95279745227670737732538614121089501337104504502892694051042692637370586096791241419231100369316973324828609197950399120099792672665500759554,15991860620635791945412466126869690168072176439882080662744664704571464265498654205065946812742625232291490463672684160071260852740797986,131005322204248407616818922511316501856847269395514004789204293259849435262964975247900236289987585902931889878406631057893295912258013083177,25487599976336790289464960043877500929653371444249469519698303058410461379793633097949637099429514553841033161235923230764145334678566535,76360477402574573772883834019144157492068771474165024957164242524408846313478573101907428028082514215821803370120,5376637732641374988141012392884375051360145010871798002385355705910118680975984917857350680800988405550406324081542674189,55317535860921028050994064495776724878453863026013039575982388747603883646910709713032244312119088210786883057422,4660951431708335020801022794368645496578183628855493144887534086233412991958802729595135383808538979162240784,568963797815958862357076434392124916108646637198888765283458897775606674225193300528349160038319473669915,4697654129345482414641318269761102593487073703212148166800960514473478170271008212878066643128356755441039204,568963797815901823856312091087350402622898133797627389824666436608030805821603638762671232045219273881447,1677031148742571843706129690780564124743528,38182514128553313291812777962725283559947443784473847664106504338660028266501272109862270222146240871740421027689,46276480200465233199556135459933215750306874534685907890698943520985584302621746651599341778697539900574439612508933260949354,2562385147830997679816124825429892174846000682517142604655677228356187319152522353573236983581952312410523807557020137323,4660951431707867741027427994720500808434784655654859425522751155227167686147289120487547534828176677984647065,4660951431707867741020962185459378765443673867107227160641658326301473174164194906055844816962839147503007718,94535326080631752096784319767286477172235887176321423916890575697646296494513285457869078915731319314795085990442209263381207347320789776361,11539956796952118175876987048443738123427234144541013834931389475476884069233028942495942835791533584081240817157484813040607691112822762,1536580149934733061519833231072057141417669597383610107760405140948176735550751662446420617551793691420013587859152790365786403098332711878768630,11539956796952118175876994113080016413268196675376155346708213380284469619275023597086283119191216031654148462484800851509196321477212151,29089025011918769608462826372106657944060115304810553594592840825070596004873033517560601546920526052016126849045161454974975]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 33132056141383765457802560430032365020238602222919420095951168127461808181522924242414677355974494646416675727554679417671947828658473147806535454546179058788645817672527292766369220326045105151291848417007081093235913090462829536688628718378186091057541829712880653968830038316273523592913571539186672617250346738337781532906101397933632423267418412960902791792272771756292997986633562683731636902325681910499074764444223186098258579707906807997259897259466227200881530063362725834557715619251211826853711282436061704723597101475040075799419831489167485120601829503845471541793126717867616911838815267351735368687587308393125391752996077694974550272221530881362333360072580621138247482161368237253454784650769176493554848554772685223728545537056654927087781597951793248386756216712233481770487040932334129899023464135086838704328539376614443932688281249458753679061466935752808948641224476348952511856751203390205105288293452454920036903356583209680801925043828261686022563257325518068759614995681119216635746025108282224352200285325960340404681980819310296609610117057922662567854014873326407509299310257078585128111317083321021482174251337160153544137836949437327463847384000979686130005424877995869442294455584196964096711502609750303878300571795789326302232706372673299370735727668596440395671853344093347601963422101899299998054311380578136083384510313249358641009714183533668966995060240624764192831744078211971242676766813533089698415155856338846789614267885233942702169554431435674205651714370913936888975692444191122878565460963212074158455763530233582596368335535682138626981141632885462144476654683765437195441099145489743344354711006802859374403247773316238486031056653043094612238890557349926187564968390041533358326437130628610004152442342977778213024787712161240064792417677717422174590615776249195986652552353339460081448046218151370087580109896369625812733662339999482853552229277695322808909466531803786723286383341783043136098273726647595147339963290443085132768081486583424993834648295848639764286864598325909288598980013433804127344907586901472734936382768933308035348166650636547421030012835406211207272690141193860033169949701389288187827588177510269758572993632114226114124638717583595453700651845738061461492095337994169599491619873487952750235485422321493922729495408060294864274307745047134615473760381753545369701564629338380591565035381961048868155833107165440570470774296757721541567641012566636616790533816146488586692486328605786128501373012641010984430961601293862580454291627916743938307752876011623687339148236347783802328182237733380567207162213876057567279201050216445386339408403039870484991463900904756840212976063948678637114721912244055909126851235102300776251607664553578430213990665224758787583857774034852714800563150160481847470898433944370590853924374891320596515466500207971532823226372404052029591341890506436295346)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15991860620635792036198390007306661735531504861164032117920681280103395012819611664471159935474904271331182694584534967781421853465229326,568963797815901823855097923029709321953573470105862690508014932333623218620821231828068024574382524446771,5084119701715686570274016238398691884634786061004935037490958391702321799276066770479839717400949679848525870270605539380,291120323348465313965660352435650770998,38182514128553313291812774482191129526025597098392908650552187693084090806966540804438536308406476668109641070650,2562385147830997679816124825429892174845926566533000701107958662791761838842667459539924444007554028611630925180253091915,38182514128550852534415197751371445877044298746183525042354429638480953111997848139929083604329842186408276637774,3496051482825508956677266290770,38182514128550852534415197751371445877044298746183525042354429638481042325869671845885357951840275928261035407478,4660951431708335020801022794242663703487983608234647913198081642489055248642585795920205532407929494113990775,568963797815958862357076167596295142371509937256716990421039340344380874716516327247330882431912947857653,38182514128554680323515753917086464420794723932933114744001092565077217800820025256310184210346148940779716983030,4398207114772507318418181807370458386335903138048421097503478537128765944346892934199848412053310850377571980819833141495,3107082175729052985513739916788576797530021929406867591855327645539329882891316456625941828139080799122215380052433025272,4398207114772507318418181807370455898991175788558491201612758290137967887228394923312124285379761082496755318700407634169,8000292136371185334322397955688955031932718933816964958655607810345015191158669993792897052484308495853795578,312791155741088583961929299979234884624746895328735437146967487598436698733524368377005098554715492605902622002624763,36030112684216379952481745366112318735040673570550007941550153932560160546190236939674416824257837611091472961324775840528636,25453217183572402057328557398332021125365939645701059312478844072257773555867853679490872918335931440909561877130889727686909,25453217183572402057328557398332021125365939645701059312478844072258165880717010870679316830499944233480415696645746524797182,2723779459450527491736689181021905821091736325269900409125733007589062725544620721810721409788621711716689331697886542079,24350805400393165656766166146609912758279532892819070580003978748801138527936808590086873179057330311447695736934586546306292020852930816,1674864454005373585503641281463206860582639991691647800654857336519858162732199102176105565430180652811361986530079782303584806353154,939057966475812664004802677868201426650780356818922553738512451831786961694233613349457115501327755505436705911586619103798897488109468154706180,171958756401410318279095865916798375496399506907450095562558579815753113828696538833351732771333130427336506924967276479275710729,1408686132440353327342353333590412292066504761083336551880322597399927003899891889743697039826789954714988334828540771470191204874507,238297292897638558528013022644366177440765148995549688678155313500336770199219200090556544255355376486353434080968561173278603532,4660951431708335024875094746889392938720349653088043983864504871649602731729190888931200047474001613248641293,568963797815901823857344133936345321191824097935627384243820215241277254942268664105345024946734540896526,568963797815901823856858466713288888924094232458921504517159613531514220061955711002910298875433238771987,4660951431707867741038370077241129983833401429386791187368456979679413122833665144286159114130500161915435285,37682752606192001229685666502081973338350165213410971847454355572387859539897915059231733868421960701988826784234522812725526,4660466868015708958616642645365018671894172441181500177358104292742590560484781601410296883427787105822503732686662777111,568963797815934417925360376094927427630966682009697904326578290884924928933824456801039740959203491166488,4660951431707867741039365695048395669982247653614038240808111213184427344338306698146150302576667831270750489,4660951431708335049319526462918058217535035009458833624878083127709553478529951090783018443718136940384598298,4660951431708068018347460727791149215933295705436206001593336715389614348983651314047952268351901918254184731,4660951431707867741030411326951164711644626136404838528473300870278627813404892149370566282182655732638398748,4660466868015708933978630195580743862485458354857239617735997375926359087489745636280719232591134436927490059586538420509,4599945386498047025108113586679922416632266521972612113989237306865276168751153785764693766912528200453950463136900430111,38483182627598191940749828904732733603709060190791691140615144548864206105222570480809038307269878339732236253472,46276480200465233199571815313599891001612814187253155674421499265368294352981310068308638906176780544914071914051365918325025,5659071313057130615134629253241842981844008662996827584927216517194485639048685134082796367538044935224532970933823060258,38182514128553039885472180086963237831753702483397976732986462277096377609820023186206799953807927039545246333219,312791155741108742486530277076613401760006899188274335523590432375066130283962315831823750536030447428015606800169252,4660951431707867741037375309351504646441023732424128369218324402227390986640064138094097186454957269838838053,4660951431707934502859934251399003661543724866113593699284563427280840160398996382332640384519303591635302694,666178349771922715035126977638487487148012504673562768750503522178452502949057384184280141564928758093095443330349352,4599945386498047025108113586667706168653096522894707304445758799749048563862967736433486209784124630569334593300306442537,561516770812749880994642771811015247255446145526140718280255361051800614151851458497784198992375446570372005126846765,5538028350021806774994508042054201800234803703957957732763279359856642781766645703084531741603038474375975009747600521518,5538028350021806808592320747727995772557866787275626863764056608042581908469061424042401354687715087880172603368137668911,4660951431708335000429169179205841199897497792202343353442641969374350349183022892054673037259397246375541040,312791155741099783507561549563484696988793092961751657036450492521276945997179685122201859831421319711116842219190577,45367528243378641100755009880775064342302792563473474048461409195597568493884262889934109824927627706617965511462184420489522,379790538807727563149542761180239864540273575477155770503067019150481810726502975111639747647848524804753424352907536313660586292,561516770812749880994642771811512570491855932168296098882897624570695028147679623657874157986532740433804675153770806,4660466868015708958616642645283520819656192468967710966496759692637690376148140178544141774130576934555050132522284464440,371650791369757828648973778599632377150834479661009572832845329807920712467602259140528394751729657483905341985548883490529982777,84176427118045890822061844522209903618693141742280566806436833529820448880741895849495398537625177477653580593466,312791155741088583963364607770270165278500773516675548577880581686073533648218296178227675665478797372501558453975355,171958756401428789473613662015093359600590641476484024685198858636206789229114609453222746981986424645082833683722392849111693628,1408686132440504635979515982174862157648217436174895825812638449771244022914540606556843626308637104597943436667017079895256174016830,38182514128550852534578172069491208893227460082840630794674686094819197214614031693706889018876176007027591592256,2562385147831162831888944835448314488523177705655477559839652648409043219385193332493476797864639483403168160925251385668,5084119701715686570270188549630321613767060064314196357114075225145538271771432081947306416873963326900788575835504359749,4660951431708335020801022794368645496578183628855493144887534086233412991958802729595135383808538979162241350,4660951431707867741037373852260901724634801496106416806840737467164636594235811169960749843308730516638906696,4660951431708335045245454510256496738709331869147185845815702366480290256276271188172781129567969968314759497,3105562016171714070285684137763658110299754122365575283179966616793841185232503650609121238734986508948127738788774472768651962464586,5084117238639342385668598431418263435909251577705658169549653556932426341429068352968485081044012575920361930386542016844,308697109349924873321996291600929352361253788652386775033148784781793906848063600558357465943129219800030727575189539877548046669,6344158341141041866705152108306745064852104070888458262184433271016751127101445552143633459376733192593474700923128766942692130389517159109461391694,187570819083829719423807767464850486744615265985031135063302887872971811344496585025906891558526099852785665445975653325124146751206628374864,37682752606192001229685666502081973325914959375665708880496353842916207609650899795454386605918215552284766732881269872507217,4660466868015708933978630195580741871674698877663217403412286649898632587449745766738558702227252262773823285526895114578,189070742816325591635943841047098249645533087137067057847657563445583145142064269259880467046277146726079785392384610442694794661537790409113,6394115464438404575272600246552049799675760903053602550038206390675606902058540507607086755200588467290882943277538241692364030170023813933732837789,568963797815901823854672875275782434300248306187741831576145716760041470346319201126493032611124854503913,4660951431707867741017480194259209701787634124289981084271784615572031728229248705900278072149154888710994411,4660951431707867741021956831932198338727984631603520802321859238558466379202014587719306144493879716193876467,4660951431707867741021956831932198338727984631603520802321859238558466379202014587750738215803860074736237049,312791155741088583961929299979234884624746895328735437146967487598435967893486383261386113602611827877705340904651263]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 25187088129888774544429791483317994021216033627290720639615748766752125644373638905451194607807483207088184364486255338375644824976541171490214248808329037812507618232715679693603726778250719911021987863777582743395319686145691570539842089475547997996419461527239931676569527933115302008872343729202927339725120780056986766639996991294659139479040032584766760033428173070379774800647655347799256019239961316290723505674567460030186118435662250500340025035872175378375022314708480803712593984737753813628293631239420963965000506623754922583766952373337265738790060185221240913433441820288639887371207205043736144781728567899613452991185089664636559764444473374101664904869589314705037323270244089602695139523302114309480394504776474912482794461150645303096851984681526079340846331736008210962909592047209902739723641051557985439011562019082045954038367660164520493740207995468425384355268037633011806747727282725777410224358141659303196158963790172001528732499958220194396788726126337909209978398886749480756528290655887055376923527869549988821869649549801827988043002005529502280572273966918202164440476446190416213601236362937612623954263010195551332776620266461284581712936472792526589303988172129925094510955450466654383541916984336856382383046201022812069437918707368819046155909588604861827839775476665308529932031024034955796079195728317063955167664396696132522495264879780702961042862589613419447445535227268028926111663139185153863657832764790508708703256170055622751021313328100398773281558835729893019029281716665473161506783175972218496383736940359622597237241332536806209269869086755070217791219336329623342709920156799783601972526673640588587629695819339786223507899966561454473507091391441093565795402491996179761741019242806271491765438334824695734038458435509268105959201568123844280372686723379396945280872601239012494456664893223869249738857678557684139961605004112647075483682428352451139427970454431502185429403266309551658141256538841890234506273731178172746716961575006111186884757449243007201308389314358319041335104366057003139943681891164330958938296070410433929900142706379428574076333045077189037363995497658887870254186021596147647555871648035451494368276153277870671200955182473961574607655187095609803849439728068719917842318474260919366096120042397177478893958630995951901125060274204755565775725871472917427392932472827979096063883386162877004407924345104108409458883066239248388115990242562267018551879523660117215781532677291465371967083635957152052434563292312013017024909010553005404406400489456575056048998493845258204384388352465225430372406505609341521788004971502473957068450733441423061024211203825967614317732445058370072410429573906991528414943597943409240128904661937998859505895741308005936121957397034339437254346455685811750843909930226849951909306099814448189947450951153976389043037962975992796023914998406402230613238351951291131676197579576964381250127131493873128492456179077706637683026363207324887398075960985409950163218704290097848781107891930297805964251459908742351129361952801407145937307905716167542258181940684946370337488983023020220780257442447843745200977677907466253049177254386189559308611069134419566858667396787318675750902667666498010133349978505797960172)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [568963797815901823855219339835473430020505936475039160439680082831844040429933421352306717300565594978836,312791155741088583961929299979234884624746895328735437146967830898396883145631885612038319208486716741110895887891319,75909557226681997960015265132428891495469272818139197694137167599635304183819327096538897532430243987250714098554,318174007718501877236570962907113685780683226570801910668502675203583281019189932064340108956374388098095230052380818981381061500,38839600551574936186104853870463770923562097394460726296374352750995117444236806844025582645477136733254886270891749611256701,4660951431707867741026930610760855896145258711715276308051727334432440878883413807782602365349393345613511550,826535263452210327648803528109325698567075238520659291556860587640741869408025885361857345483624157395839,568963797815901823855219339835473430020505936475039160439680082761063977340899461640605564893053864491904,790699347577365460279884451620230590117128910564904898998460762025321199469143310235763305591278443543425,1023632800763857098177858448799348795041780042277308450628059628525555554071880048555374564891525583584130,1037071269216923923441203102482759460710509915260716347837459563131338305298961014227659829851155226278787,1131140548388391700284615678266634120391619026144571628303259105371817563888527773933656684568562725141380,568963797815901823855219339835473430020505938082075293393117344279168656303443149616904839549577074948997,568963797815901823855219339837283344009463052742194992081356203457208389661713727408838805716145472125830,568963797815901823856008615780039704110317975886195894845218347520121206303190331993446247890590973934471,4660951431707867741037871721961871202272677121174506366533937369749982528667753072203116466138695340398853000,4660951431707867741036877075489051628988366356678212724853736457448387833232709884972500933781278695637498761,4660951431707867741021956892729534973291437159368331393770996112322757638674128855038807670900133385411345290,36195376676413942138915702049028405280617216282982015166336647613589926233774263293135592792607522136105443127473709389036427,341866418934199791276178585208192787657813242802510700721057878878833173594626253693107564019479099851998583472043987959346740108,568963797815901823855401465044119592120904636028803865337177808402225115421016827517089728368945838275469,4418380941945061289535123933748375122309266938314579108422677398487609945790279682626972215298213050696431967863862049678,36195376676413942138915702049028401205550617141190269345134506298539962450636563659668396085445695473556524606775230271175567,36195376676413942010488739353906901198645577422294609091508042412766782356337212300004622431958242567576661864484113645419408,568963797815958862357076182428538735708605395508425386378571409060120041791325950668646358819349377170322,3560993287111517386039194258493446610979220301269344584074581241552640742390252783616083141436795864190961855974091111322,38182514128553313291812777962725283559947664667331701973783255029389168711959443544112669980948777663785747987355,4660951431708301625631731700728812384093250506755234918270992453981467979977945659289546831689744756957625286,21156353386435786164141111177362308951333364907122762687761105069657253343363356824428531143907971323535419137459728429464524,2562385147831254558394294698035154718069111363504668211353435091931124984544116241266794303583835538706485184285150133217,1419778842146258618422427800396227874807589324084008249428910440794630918751300456037120509480831776031001421127946003865138546981879,20991059131031532993096253001099399088094497419862396534075260497461728470137574414587491228146843769188053219598234384710655]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 76719922880942073114964044630420758496191448518859282120581560559750255205040462752007321306062534170536827978335706237884334751564283794472894232503627534060882996294400888797356237775850178677593968068833250717783004091921901434495018418750278613744154885888525808530238193388715390082498449736878790801774345325210805722032106953310925771085311959516492158231996464288647137283846707037505253954310933990160976315283149200782265658688001207228732233112164511499237767132526793214692973770963093834582707524046296389910699194819068200235177397661159019208607613246434905277880447837048215193122015918258520318346527904012048251294417570125211556864448047288510644642678632926956200976212586468238209130958457260780042162138399837344943323255848927171076483713544018218544516740672977844517572047018619196868101237392939580811938577566874257593771540993189739495067946084242246311760035364316612893663531595997627493118004173943153935637526889359578234276133319528256300169647777861552545365094510744918776333035626818403561141311986052915623790745046473602781999975938608206238077192994117301952156534472478573612955685299789685264427178708977232270706195786656137937580279700584252186476759288898559316152889708020401978293861016068653569953110146662472579710676266231071877145696315788141272676860470129918900485221626391190128456203679935601468578577869876674685047614878353074023071376529885911114846358996347907701994875951598796797963862442366289438317254167529477526982759552981648080379357505642849803941149980179710848209967199325596172221146377601334219296880332624236042635206762968646939034583184375402445079492961380680234059888154520230304664732371225509811415648504122726562018884657323241902599218646000340359246671703843153785440068885889410161444777092627631167822013494750544484446228028872266015513762059473568356737826063499724217631535823228594153855088563701509000027333674513740550188641043688683426524162548371740268890192388483428485847871392223953321538897386014469157916059724831543824031571975941367073623580415969985246067285181608770379409113627533023827176010275438861261188313008909071538820248731010770620437515909995141790421898030213191355367945058779583463015144234776232938051679873149045451573014394749224089975383509040060724620173932429005883487554400368944796786774738492403670449251144120224900225410388056750303624358646563587054591522665455895081116971622813509737126459367116570983367332382302598897905655065668715746110075356315510034267475584539908673917188422443241620763210667011269749197903164286273317754750423793383263082613542318764599285581243229664222725999610547176669532107265880070039370353000056863181357743873742821595079111048259788401154477532297659385762630574279092381076814455844282665223604456615779789042754144981319665141844831067438531535266241975972169087358246032287416608416789907828489855255320721750182296648953603825641236961)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [69453588600573953107259872470188285437042029563933329049822404410371660764208805442650441095292501050,171958756401410318279095865916798375496399506907450095562558714618780873488927828456088253494158936327662731028241041564299803710,37683902638704170745824625129281722867965889043846561776879366174755990590052379027757676905756037778606868016297651766148540,69453588600573953107333990263471128424557149616653734790711994381687543542595041598926972841428631025,31167118147081261811821546597906348045474624404928832153057646335090412238127058172211182014060075731319133262197527638704146765007835689162658255486244774289225243934981209599]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 767546725260127173497673094905017584531755161550210588156496929784155438317610958982570486597172927548154447350028513923943825747066779010167066244921146668941358544051083121932504519608474255911154457442135261494774148023978541592018173052520426473978658500683577783282381568804264165432091051159551516714369269332514820704338240623700318529779324133609211688024547940835125685537065512129955500461785732195083810208579770414436606317711717057234893017958103193391490446699019857558684936617006075721921769325925349588296366993195844135366651562280974593916273875222815996948549744617348314619562010495365739345283819532773515314906792790822090462786445006353669802893074914194710318935424861006039542760036581890324448599608649321088868749620642765009736068745405614275165230791014435162221576929960538140367139332562709318947917999823214688708975977402689453811854522304753771853779178780604054345034812162550074589563407255312138379470801923545588851870288583548680305338256961079117441055457547071206569673804893123390762133654599221903554839292077842055744376213914547671812148706315738489477477328514933179397388752298835190215047203918334494766476447327280967139817760153811790424656322857044518652644682618608876275604092462321659258263964352423017699475690388061532128593305852347700987101283109074931570278925707689627888556264509983591370606204928612359590487693005222222800881043808323091604967427468945701265690536837496265377527185203505773594587792699100711535250757747217616599339651989435496617735818130712437386589631249465120550112512707324604130555636082406876603792670588727359739258594406817526489220784846205826837550632205209083389245327849418614896196900236400498425285935838468557590639389241070943044235257171443120763912012272586530108690981669753437484671934098818874419273584957055570176076476934122773157277926092909500427244030828813834880384120448523540858417482405759692613897797242062722112570610938682838785699470375311898580790691846161079123090042153108346246024014997053496068704154692378506551966382035869630389163326803107712303827427835488075079118445058684397976531930299842151869782828059767265750933161033635929525384023931465424085559047105975979868515755842137403804602037131489131470756849755422264064830370766809016303271636402822042642374319209607268684112234800841788800357151513611406775145251274851324322520050951236518089963214755518385982416829706836736808734196443277204197090089436559655623192741065382486172291642697173920848115289825566578788639353787595101846377799468488987164366846448990232283126285983423470710939086995230454154368330768379907961012909841550754642632961613389885111842269924683137076009468162099494709934783502262123777448651898543297153515659127753622747551271280568258329325688020571010843155253187056396994416911663689693)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8478221264718500135163558651146030937138919624503580206277148975875446870626825552875146453302833]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 50 s23 15872 (Replay.Compact.unpack 50 15872 3900951018337312501872097305606437893587966092448689426855223517753094956154172421932967201462762940966035970196453617888830015132503873939267436395062372141804672050929888560209049309598734396909129236840782734800713734751195964981647333185700086917641263103133140)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757981678512647810110511519899436433417104315579105288 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 15921
  rw [show get s24 15921 = 33471151037801232743981757981678512647810110511519899436433417104315579105288 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757981678512647810110511519899436433417104315579105288)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757981678512647810110511519899436433417104315579105288 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757981678512647810110511519899436433417104315579105288 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b39 b48 b49 b60 b61 b62 b63 b65 b72 b76 b77 b80 b86 b112 b113 b124 b125 b127
