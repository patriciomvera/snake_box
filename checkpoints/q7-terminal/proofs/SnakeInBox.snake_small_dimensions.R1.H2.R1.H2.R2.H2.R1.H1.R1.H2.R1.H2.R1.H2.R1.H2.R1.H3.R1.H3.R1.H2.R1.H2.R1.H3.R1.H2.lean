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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 57729259741193) (leaf 4342025))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 4342031) (leaf 79720028971023)) (.fork (leaf 79720028971017) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46730922074117) (leaf 46732801122309)) (.fork (leaf 64327134912533) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4210967) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4210975) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777233) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (leaf 4374823) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57728186064937)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4309293) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 32439015923739) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 70927023349823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356260921) (leaf 35738222010401)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 55531042054213)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4342085))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (.fork (leaf 4227401) (leaf 4276553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 52232909905947))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (leaf 4342109))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 57731139051561))) (.fork (.fork (leaf 62129453998121) (leaf 61030076801067)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 69826572574827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 69826975260759)) (.fork (leaf 65428660084791) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 4268551) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 4505991) (leaf 4538759)) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 88520417992845))) (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064831194602836918288) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 88520954929301) (.fork (leaf 119307280507029) (leaf 101715631349911)))) (.fork (.fork (leaf 119307817394327) (leaf 119307817394201)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 106115288539289) (leaf 4424089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (.fork (leaf 105014166282395) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 88521223381137)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 1044890913106887354728030945318) (leaf 105015642808487)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 131403384741935) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4522423) (leaf 4555191))) (.fork (.fork (leaf 4571575) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 105015911276699) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 1104319288916514748262167855166)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4489663))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 118211393151111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 122609976598727))) (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906181) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614550) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 4587991))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4424157) (.fork (leaf 122610245099727) (leaf 122609976598687)))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 125909316706469))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 136905372803303)) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 131407546245347) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 141303956300009) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 141304224768221))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 117107719839761)))) (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 118207768354841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998977949721) (leaf 99517546799151)) (.fork (leaf 118209513185331) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14362435670)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 16912638076))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776651) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 2629779)) (.fork (leaf 3580051) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3842211) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 33354530862)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25704169524) (leaf 26106822708)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 1 1 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 24764743744)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2891843)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3530819) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 25 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 26912292936) (leaf 27449163848))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 31475695688) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 19933003852)) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 23691100236)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 41 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 31475728460) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25704382542)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (leaf 29328261198))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 34160148564)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 30133633110)) (.fork (leaf 30670504022) (.fork (leaf 17517379696) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 23691395184) (leaf 26107314288)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 29328539760)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 35 1 (by decide)),⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31610241136) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 57729259741193) (leaf 4342025))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 4342031) (leaf 79720028971023)) (.fork (leaf 79720028971017) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46730922074117) (leaf 46732801122309)) (.fork (leaf 64327134912533) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4210967) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 703197093815532109814848192524)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4210975) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777233) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (leaf 4374823) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57728186064937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4309293) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 32439015923739) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 35738356260921) (leaf 35738222010401)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 55531042054213)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4342085))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (.fork (leaf 4227401) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 52232909905947))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (leaf 4342109))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 57731139051561))) (.fork (.fork (leaf 62129453998121) (leaf 61030076801067)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 69826975260759)) (.fork (leaf 65428660084791) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 4268551) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 4505991) (leaf 4538759)) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 88520417992845))) (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064831194602836918288) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 88520954929301) (.fork (leaf 119307280507029) (leaf 101715631349911)))) (.fork (.fork (leaf 119307817394327) (leaf 119307817394201)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 106115288539289) (leaf 4424089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (.fork (leaf 105014166282395) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 88521223381137)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 1044890913106887354728030945318) (leaf 105015642808487)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 102816082665643) (leaf 129204361732267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 131403384741935) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4522423) (leaf 4555191))) (.fork (.fork (leaf 4571575) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 105015911276699) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 1104319288916514748262167855166)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4489663))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 118211393151111))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 122609976598727))) (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906181) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 113813078204559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614550) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 4587991))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4424157) (.fork (leaf 122610245099727) (leaf 122609976598687)))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 125909316706469))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 136905372803303)) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 131407546245347) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 141303956300009) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 141304224768221))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 117107719839761)))) (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 118207768354841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137998977949721) (leaf 99517546799151)) (.fork (leaf 118209513185331) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14362435670)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 16912638076))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496)))))) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 131955757547606)))) (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776651) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 2629779)) (.fork (leaf 3580051) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3842211) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 33354530862)))))) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25704169524) (leaf 26106822708)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 19932823606))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 24764743744)))))) (.fork (.fork (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2891843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3530819) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169923)))))) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 26912292936) (leaf 27449163848))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 31475695688) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 19933003852)) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 23691100236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 31475728460) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25704382542)))))) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (leaf 29328261198))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 34160148564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 30133633110)) (.fork (leaf 30670504022) (.fork (leaf 17517379696) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 23691395184) (leaf 26107314288)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 29328539760)))))) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31610241136) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,290172598689319272514359298,258740527919806058192113667,43893531317140859200334999466348549,32886730854116157514563312765433374896712696565777,25151990491887668129870123727786003,334986226631124635566015799560618381333,1644360053834124851059899494347431228936214,13470597561010530488816491844017154292746227735,43567269502090665129625028923592730,233962301555033768375663631139632320542,3169205089899514502266808700959,334986226631124635566015735788138663968,145237708833,3644650234838908657026756775972,19473153499449085832813181545222182,337644439194149424428049649083057311785,3644650234838908665822849798186,337644682622678749505226878858565652524,147387617325,146314006577,139865002034,3347527697054309484932488564788,146311647287,146312695864,290167876863336524384538681,16227651028448488187694398508830782,42918648374063510722972253082226752,3169281252668872079474821173320,25962752021863400093065534578921549,24015492156778941549673108508282961,2341300876828104719811334990829858818789484,43162096766047774152942870219264109,24989711368122979023220606944546927,751328401830199965595201289394025873053751355124289648,43242750948432238402841872903016562,285803329829594543882776625237187825789,212690516010896621932307325074059300996,2911758290802637286683556647049,123848179033844748481815599722615965060696169687865945606384116906532745863644174871728268,271179956122054270383555546618413191309,271179956122054274810828167504234025102,4912455596463784758257670164624,233962301564954213651421275946368667794,37321971159045143031472553543995540,15118008024378420548388010821853661739129636997410272748905653018143011214021415440534,289791500822561956476607493682885169303,311059879228909325849004238567654428824,311059148824479106845913790120268009625,34887794776707811614253449079099549,42594189297145527381072347183255711,35374632025900666463176820036079777,244591987919657472650655796081387278503,2504646385162247045344412018594736892186794,4912455596463820795857493037231,61511720275220202856504449707034830094942297597978924974867914905374462130,44542568424457712653901311507501240,113278777098418822272698911679437475072252835991743,200727545010123037155373195676716568768,1644360053834124851059899494347431228149953,41945152189828673927506035142103234,334986226591504507170974256626002563267,566724053073785133710684337357815753622647783010172980006761936879481484702116874595630865496298057142470,32453915510860388584745727925981383,40242687689799242288995239051301066,291121134486348403863161126539186868427,200727545010068633427437175704557555917,60628296742831010691712800956663370837028555649541115495807111804728152271,24502874186638529578146048844828882,4476666848432088471460024291540,1644360053834689409746400777396955475513557,2674044785497858175912212893910,904031575804392245143645056591249485087655456158093528,110356576607101797108096338200095887757124739272923,60186585016131135529067058741051183273434410158188931021006413337659216098,25962752096817538833002882751959269,42837340469862738669863241236418794,43486615319706200879726026239840494,60517868840777082590863927022440480495152063388853109575654214500401582323,60959580606971678673259751397626210124108934363072014315184616050724737268,45110475893359959425771834543509751,45434994447018386152554990564086008,138791063801,138791325946,138792374523,138790015228,138790277373,138790801663,138791850240,138792243457,138793685250,41944676733798531495709248820711683,42269195287456958222492404841287941,5159862238438462143571863867654,145237446919,145239019784,145236660490,145237971211,145238233356,145238626573,145238757646,145238888719,59744873210441818526921152206291911579114813701103306016746308704081842448,59744873249936539446671234365865453644477539183970026281476011787336061201,60186584976636414609316976581477641208071684675322210756276710254404997395,140938350868,140939399445,42593713841115384949275560861864214,142011306263,142012092696,142013141273,142014451994,42918707850803954107855503203832092,143087669533,143086883102,143085048095,143084785953,143084982562,143086752036,143087276325,143087538470,43242988661935772078342186262139175,144158789928,144159510826,144160362795,147384930604,147384471853,147385389358,147386503471,147386437936,147386044721,147385913650,147384340789,147385454902,147386372407,148457951544,148461097273,148459786554,148459983163,148459917628,61070008509025606774108625331849100465985426623760020235337513355051307326,44867086978116139380684467528077631,149531955520,149531693377,149533724996,150607008069,150605697350,150605435207,150606680394,61953432041414798938900274082220559723899168572197829714398316455697617227,61953432080909519858650356241794101789261894055064549979128019538951835980,42269848960903835281478738002481485,43243404621879115461828206064210254,43567923175537542188611362084786511,159518069715737120298897820064782913872,43243642335384419916664407853502801,41945587930209488362755018442871122,44542112777886345611356556604084563,45191149885203199064922868645237076,45515668438861625791706024665813333,130278948546192657973803832949946323286,159523262527675440884594720916302336343,43893095480028267547037878207058264,44542132587345121000604190248210777,44866651141003547727387346268787034,45191169694661974454170502289363291,45515688248320401180953658309939548,44461379309302662587322272380752221,45435014256477161523720047385776478,44218069680258061298283212308615519,25963197756440607443559670334099808,40242836246231619887554211526119777,44616245247897391077153818289322311238248631545976959852332830730770223458,37159692081219635016118158491750755,421583074699577007624116188699294205727949112999442294642514122549045792903524,421583074699577007624067148841986497284481645894573484748638322897135917633893,2931508511770125558515583160678,2931520601028285667213412929895,29857420399139886651724736125899112,37322020676646271670718814619046249,32291636424574613711617968346075498,3169281252668908119266956415339,3169281252668872081673844429164,2614616409171798506208734876013,4417277155666058993050818908526,4417277155666058993048671424879,3644650234838872628229737812336,2674044787859293618926168248689,2674044787859041417347035500914,216680227991626147812073671582868935027,4516285765982939033117443494260,4516285765982939033116906623349,4912455596463784758257938600310,29856974740725743914825768683082103,2931567749578026538715247284600,2931509719957967308410813944185,3248480404358026903089242706298,3248480404358026903088705835387,216680227991626146631373964474400739708,3446574989898129970780940669309,4516285765982812925730270482814,4516285765982939033117445460351,4516266421989107470946063880576,215350837716757361802056450171237142913,4912455596463820795851050586498,4912437462133768681051288768899,280485769175771770241808299742280749444,280485769175762097949789580204547707269,4714346501600092891192249684358,4437086614293820249297305211271,3169281252668908119269104423304,3644650234838908665829293298057,3644650234838908665829292249482,2931567749577900431328611144075,2931567749578026538715785073036,2931567749578026538715784155533,2931567748397308810611199840654,3248480404358026903089244672399,3248461060364195340917863092624,3248480403177309174984658391441,3248480404357900795702069694866,29856826167367962444069992995918228,24014927634359034497631122274652565,28559851265248772635984480359682454,25962603507745050016945417319616919,3644649025913053013600563106200,24015492156778941549673108507726233,36348613544294680262278551577203098,265862394982951749853871815225852301723,40242836246231324739633639013781916,2931530272877618485211369181597,24015403004544226530929624579445150,24015492193046716318264766279848351,36997502145959059064354061806735776,25962752096817538851015082238054817,15118082161171051927745803491004075238739445640688322830799575113615497310415772488098,15118185917217376523659135647334240693224239215078102194005651915235752599783447237027,15118126617191025255451742744472886028783971903967727292452754175408057353241047110053,4549711394572603867728902718383357571207631271,354244615838900883189965544579389297065,2896650335649181557428597256690425469669802,16415090826825700055800637296482070841635934638,4516285765982939033100798300591,265862476172014914599450145013847560624,28559851377683448706738262461387185,305741587804228498985678562294759821747,10544766670267242386942714080437423178983288814222006817204,29856974723800339718400574065512887,305740289611161948329642283204863234489,34887794776707811614198458733531581,8378088716806135745860422735555490112196920532575695279037152039572675855923612818144349704720832,36997244631460116396829827500609985,305740289611161949215212099532488085955,372203474579307724337596985681841820101,244591987919657472651178308204752179654,40242836246231324307301269732037063,212690516020836410021178806148493480392,212690516020761455292052988652118086089,4061289051753306886857564558375087452560184223482720116026067207357219927819063754,60628296754353761075049633641312848063612050892778887415393384592743633355,495762823700354856036538613975077130785330521148889025884034612793308523827661,61953432052937549322237106766870036950482663815435601633984589243713098194,285799435537612702230394078295844393427,2285768229556779761159840875444402562909585417964444988038311495390061945058076080722280747479,110356576607101797108096341828201692331500465590744,2880193821469335973430541766318724724396505,233962301564954213651349218352329396698,372204367015233805325378681560091398620,233962301564917945138836957938135863773,28559851377696583346971692378362335,28559851265248772599960081387229665,334986226631124635565961729976810869218,30994037667163149499325408216027619,24015403015424558907461287151800804,3644777174263631538332431290853,116933333969600480352114218839570596634801348809194,196734749796073853808509927370574139883,24015403003335005581428613681811948,4516285765982921018718397141486,337644682622694467902191211262225814000,37159860451945310204367207345000946,15118096970797677659919689869012850933824034172397704520392803602952356865025353486836,334985658634516796935778865867843703285,233962301564954213651331188558778077686,36997581374121130480728698708562423,212690516010896621932289288684243522040,372204042546194121397460360335843201530,253903155390880391863926667978708062715,372203474559489802933572223882201469437,233962301564917945434110979303439077886,24014927625896553688260121381278207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 232430224973989448390157253222361756613574052254520448461025578673493376468991282365449258374706667707707731434495277319742722053159034802665702167671391621571293017994007325249271731113087069254836061325997090213367372125545813700579616698202785177504421591092425210039697847128078854435177756816085550500284497248089965966550773387928416894122615208267597466123385467906368675498387541827167515842782806296559837711368596583776205907974409730855911820923910430808301821484351946420726773704599491555130208967412486379373204807959494965525561712823820485116170798479767147066289798370532720508813755491770859211706796649994038281932008086656477760012278012696513818128589963091575954927573447267266716113292090275194204164443264176917212322558740238448859667947537978875475427978097467838406596934307598958983931526365258044218121165524405028574329571386370453447799404675152571311810442570871058800833642273479155840901142026397060461822816933686513825713459689781302392971096954723500761902917624606739386015516548719196817312009595979561736649478293502430060199266697935296788073455255303175858270303802003198700616750066106684820010762175513985533729620191916935235787617826780718424829570321592154954566334357371960564477025761581331326005605078227920881060588353680408553214023083199978031823747224659895144914061129869641938137551745398588571457604694479153628332531620615529660703386357569890112501122399379477547344098358816840483954467251038712611730043377718355423740969199896720036436938492019556100397954752221596712037278419943220093343321005268432488087577071983791729984344955036446947106895671897578842769166017601742608839049856633502463706672414641747575336867615539923016970803227576021603902111059388054614417356248399813294409330846043749740672516699936471937418152616592469332173536887162792992421976385279267263040137607335470700516295695752528232746462966670923044855253568061770731453394808265541582493852383717567296112904992038317615871600849700568088128849733235049990360553754558986719637454771062596225320532955829911876134932352680299480972634150384839411684299617115033980095998256252866883510771110543854918684417964549431788177224068890445772225118109888808489139001049977175474596514283929785850486838490395587457913820733336186728247597619461454480613819139191826091515006196443166282238903913500631671568590379365382594437802392802120201294312897904072017435372950077677573724882022569272858003204980669920978348530735276568169181609064027060479445265226753081193386489957171056903971642509826439560222126041546702766290616013436700322596079628594300367146610814445751110482652102120031194115099912931935692981366863622093204698436948498365273112769404139269707098001870255199845188847661085566607205947973010711646412542204256149774878053745126512195337591058564953762277419304797151810311910259362478067189302710618201229442713120348036393116990430001822622329088362633524975000266052233840435050999060972955392136382137033593556731634562768618452434958823674797089044704699232131366803235401201627063524730518991221399856826020920970789942373970880011675762548237406843244043139874196146377963413897471589295752845936281337455893432817977891405021391945025734143715398220155910517648397655470502106660246384621821556091344278352146846902966263542826065984469480294263591186878270459036062089778391612484760306990996214611714073433353991230052677781895908730727165143494022197888488188930095935114302621798574044944455287474608210468432284637539353859833908961797906929949055161921031241510183354791460122012474065479028137496910385358609660450807477342946143653687190486944524482378978139656039867675314474455015081479817202174425134830268495680464835894585811651319162288748446905408806018195418932495824198182864760138008886654640711288197960999339105500924175462277496899250494470076929044385956705832734961793406028289101794055852286335911350793281736482208860542824874647718045520042625691743024923340533483499726377982272586194230828122598397855004708459178950766002495775896930365478407868916803056764952385975603742050098453388497448985042117729378829033232540236743542121773889411757064752578598717766299254976719842801209813789220445846634201445462065070832977752641624206554876657953758468860368716671321637647282727336436150664663809537265322119418322679042146574)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40891843652660117640549271938535937,265862476172013705378482625205320028674,1644360048722908113337516836491368429031939,29856974723799896564089489206972935,253903155390880393044860577660962050568,253903155390880392306648525745857991178,41216362206313673940457628393935375,37484250253795169763518807280128529,353595011675925481313622101479824364050,40891873363221060705815666282467864,34887794776707664004217072038154777,233962301564954213651421275947709501978,305741587804222453913786439643521487388,2931567749430452586125570871838,285803329839493228493781202322612228640,303081509101040877041981006692003090978,37322139518890043049210806425489957,36348613544294532688325962169225767,5392486335268247272759700901990848625470136483550482669009357865751084,1742442458414731581779862038066639269794355,2931567749430542671314674815540,2931530272730134617810258924087,2765985240045063563448456260643141984326201,4912455596463820727671933407805,2931567750906282192812317610558,13471261792859106092296916727057369904702591551,24015403015424558925480083706876481,3248480403915305045320213467715,1742442458415276285070030045950112242635341,348928272010818129802198241841128772175,110356576607101798487359663146360226311469650940499,40242836246231324307301269463536212,334986226591506929154738201590283113045,334986226591503298392206174830169166422,334985983202585639082281626363433325143,40242806545342526317200218160271961,40242806545342526317202417183527515,334985658634503496390561780943600489052,204715715527663444600999124053932511837,15118008036139438210343080199275388802959523932601435137111015558113233400116679053919,159523262696054630959053720231920276065,271182714529760371142857923549102608995,446096283949101959950209638,311059148814575586827084950650304991848,26611551472501694385977411231715945,26611551472501694385977413647635050,1030085803425866628615685378669,24015403025094932410672598896251503,52093929536524157817460,59746922256891272628211879217961830111700287898129891710101765062634279541,7400915129740113609828222773030196635379492068914551129770793161233015,15118126625333981705703851065181758931712814966960105867178824305252570873873961357944,19148843016445345784024781799428733,353588683574009687255113186076496532095,14274088589428934525289160130143254015496196736,86177518209,2177945404801433382491942245189513439089282,37321971153000070040366024809943685,271182714529756741413920027870466151047,923178077949725387374316977642983419667846983984495596372004999817,354245183993966258135752028319805182603,289791500535351403848500148974770360973,196739779833637423912077283177338770062,29856974723800044570495402229895823,218001829662727834747198721987784577680,334986226591504507170451836862151266961,26449272401930184010181749831209618,28559851264039846780347651235779220,7454835023074414889417556803204235896726766357759632274733000381731478,22480545122202459220078537141772799714786742936,233962301555014424824607943530302182043,233962301555014424824607943539160552092,289791500574969112473386983034631885470,446104400660633770826764959,159521477319078196647846131822777864866,34239015205649089571513020943798948,289791500535351403996074101564446773926,9024387452232821558911250618473614195940164889310489744043,79197344432,12359355137134464769461241130449369476078844515476987122354,99837132042559936227970312324337042159409998470164813987484341,3971604240612295381216374362807,6794624082069071378419202163056156108775752598103596330679243893379772,1742442458415038590909604812374814252602046,829421885018197189747054954505766033410058286035124218786111820479,615378959296248039395660482,40242836255903469112283620210807492,2765985240045132897769147393483157471630021,285803329829580036330057194135986016967,36997502145959058812132676432302792,334986226591504509679803576414528869065,61953432052937549322237106766870036950482663815435601633984589243713098443,25962752096817538851017280993006285,200727545634048443732645679314963469007,25962752096817538850997489246409425,3169205089899388377286107468500,24016086405474498940258565040116438,372203474579310141894088338353777873624,24015403015424706445376282910921433,15117963560215490851319676276422781815216251825509042546365411510393709969074411573979,4437078158896686718790319641312,291120891097433160043116065561255809761,291121134486348403863161152928271241955,1287202962679106736687261877917840783126101621098418916,305742967166545125882749791263095395046,16415090826825700055800632573809323406120719079,25962752021862366931282223063634666,212690516020836410021160769758677701355,7441355054562144172710384457341656709353099885568120726906407990104814,24015095995414188626730668753359600,353584951561122601090581810463697343218,25963197680277837977869680838185716,289792230989307687936742755783931466485,305741506674584039602324779197553578744,32453885800303577860326058170487550,51462777673288208938484759380125304844297075914864927337480264015597048575,350936555684355638941192705867319153409,40242836260739172552926703639761666,25962742176372263093350481607529219,40891843652658051298895665718629126,29856974740725743986942745207378695,24015403004542750683297541253534473,337644682622688419878622027969315345162,24014927634359919941346655232824076,354245183993957794326849152608494523150,24502874167286566609022247913329424,289791906767859638938543304787067802386,40242836246230733993472114470327059,212690516020836410021178788556307436308,212690516010915964745421141548668556053,35537247862103076625400500556862231,37321971167507476194809173950993177,271182714549567412066571908728794911515,3049095516376232303599166139747339716334365,36997412994933269685059215350305566,11280538133259982205459231384879482356524236259778277806879,351586159847331051444157930458828608289,353583896776796470836774495817057768227,8444846467283146585683291216732597613041689513247216932145150712679603963914356879279853915116324,206045106079863439670147300489048036133,305742966938749651101484358611524522792,265862476172014913714006429475520647978,354245183993957793293813470082250150700,362235400544715411550911641877412188973,359053624936848659371365168,35421351714551235121971,233962301564917944991317048532981879605,2703702151933648721566110946102,4912455596463262281318677254967,719135511738427208610410200618181881957500350050536984710443471674,86579893114562619263889822911993734946443950300009534449816383,2703962104782417766923493151553,162184233775764140360870569237741704003,25962752021862366931282220647486277,29856964820279730161315023364264775,233962301555033768375591571344690516808,50825521806419272311473159798975916916041957005400540793803597,233962301555033768375573541551139197774,29856964820279139865504664390112079,29856964820280025435358374872519504,26107577849692495915206403794019488964062536628258042716666856674098371287843990934358,5002634208851792915230376784507322705297291238862170067803,17841728754137066366703285211911219340810654556,9367666429272003402220318424856123448661901629105489580895,29857420400348812579478538015904608,10544766659305177198464030754261610592244464140991444030306,6277823172065403350098167165234701435577317148494048269160,233962301564954213651331188547771994985,26449272401929003310474641363014506,24015403025095965428340726094664556,23853846944154740722340333189534574,233962301555033768375663628940072194927,36348613544294975482225928046416752,981873342138933371907235151074264588857644951395210098,307070978079091239923713595659675702131,2901971892952276043554826052449351789286260,40891873363221060201375107441267573,13732644744760477662857886165045544297675492750495447061367,40242836246230734389795478748697464,24015403025095670316473141196264314,24014927624687332720740317417149308,110356576607101798486824804139141376371162039456639,4642603442780414452782208179956732175122446771984471872506885383310066103044102852155085227025493208356098987,1860309398377004411233587604649650669204796445804175161903099163633807153836626916,16552040888337413584035503648674790,15239654596932505873298224073057659200624127407544578362263680267767102467098958664698,1377628529735974843405736649235532102374397,1355845140610607562721184577509216192173054,135591640916524620577515816524635444223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 34649530186175781971394614926847287063972261943924723719811201918494385483037119545488903580874252255446368990258984150396516865003367008096619432486510224602810524870926616181273244457401857742800270223739102135983275278115530979292400269739096228101289647648625231690350320949823310564785204833329384767010513466149328987408302285152692154714404218149430239164453430819143959899984480021371866419437972545799075470370220685449769653381114811894844989235086244114357500179060999015795297886470686786131289279903521493422968920124173181018787683173092950643040167072028075174708343322658883722188351228981842223218617034602204446767581136062780842329039282129468437222405641832859793857100846405107673376736882910260173714110038480899986190780611411762459255547916390936738479547365098176069833153940364508569587877371342039464661060627885868045005637031464868740724447936048422168055547029413145794080279094911806899908906945314059091589984657028386557633377231919939253094175466389112295869044182491845501460916654108745267286083521425241399084168153549233605374470154589959347738094204674351561739783021460219456790282513799953478854701763110146591396527852263114616358790755986086400119335619061351142183648318496318890791308224123224103650211727261888536509595985913488703418077418883918931702964978722359148826121087181297631360949013651574676557101914976035088098003061565484876401795482931962485898774346747554956193682351970083028861915989954176839304294200098541217669999987363155946162196781044247693660068422723346270330753080566761399775880697585940903000082747647864167168944918994990169183914721608819163652689780998375408918090685484277345640231738464264620360314967933891349136748332510619240016667323543200954063814673071028837104855273762066986057006834642118552115019672769312441709023345812241880498888891996388089368873311420314350935859361052135498563695508841584462287108861842481481261687154866671052256606327512344944752766552027406519918387122394091461228598724634704962262930771393525098544344492000387422257963045389404742976761316393576401321261122214106716056071508036148968876141804507916667868743374285495260335431747451454338528230102761330842607609491325972913659675816541201055290993323804876938393981690554851052036042316260719226559132575617631720820979453566803535901231687251291472839918513418934137843105628436759061503154633906898733512350720207807260393037577549470833185302396431300792737970702587306338423439137855978786095652831560778284769874551954100271871715497768429512603694624912866629340965066979555420061188830447972566816918037966770183558118309203512738801338827397137309171396333897736098662717227881476793793753786908231302511561055698134171842300137750453616527886796841458187103905515128009971494860741196786591266071245231872231058733176022101549158273955184683824577441344227248229030730994706808448005691863591242511448038565189655835118241652145213242843017824354539907917877142770461367972726990969410998752522057449363147954793731821981519286486256465929833269819680151080764028294709765011734269810890300380137769907347703337085961018809529722476241254283704808944472444344157273300066146434069898132472555724882657149484359412512103227391282459524905756638843560278654457797988996046444490474358362035862291543582707078512204557401900537492574246756202022228825994665064159053966461512489314713047594475880093355940173106190569794450025609407109448613481557614203911644590056513651945274930475659672794839279974458917623971158110270037034848543933419247562113293147366696233834068834757536421282041474326871871792157853343792407042306212758)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15421779811911599723936375649174055209466695657006003965574588036034230125532229407766,126335341702677311527603914931034671810642302967173134152565093218088691405191778444776743,334986226631124635566015729183552705832,16552040888337413584035503648675114,116933333969600480352173641170382078465030152787245,126335341702677311527603914931034671810642302967173134152565093218088691405253352170493359,127330109592299934159466625984923274673192720568934930967670341749782943113518479213336005,8478229413858387553069103990740148172104634251912085431169797922007247758101690431615069771306483,21262450744716682219813984795771974088645205013676561330240312009230441462689480871721636791248463949777269692483168081556355115384083967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22571527471529579685070694079548905182756527218920223269896581528792440846052705268025668346603660090619920994077163678959237156258939983846465035787253016275965227249252301072954838966749768220169880087556045950093742679438990879546054835989565748311733246911544952053997688016829932581595917155296123347845739386983883604789068820799255067599065716023384945291291005975544685452014436824281579200808628246481039641372475403355801219919791801371514228001673673284742071032892551772878015673213526495709002121343262031059571829105140914170480040117773140040807891318664574085412751650659656166349279287219923289585684603545609865220276585888705579469448979677972361024323345765324474274329331992743322478776210855831945725706605594717949838129799751858560819359430239205477657575306764870003998066054480255048520366878429989633298098421058582032092241432258721345897948128780327929009838454920278645426985057346451126467501987098974905048862362506110355137154346196480920742361382656986454100390829258729173201572459521576786544795788668118402586666882192696408749803448457620701506913359459101616065569729166875339786220968792929570741747365309838208007139854923890770998575497904207535302076215325700213224406199893895478436157296654952262554349565349448257515946579143689131508529890115349059471153027563650406487107800617682461933549848033631535347162654162143836058596445794973222717545173821996598218638949976608729882334899551656644146917672674121636721075445431157670904162906297164102482754216765110324862759079202420999480766811369675502890380696725076557690037829217176253775127893982150500438135310951724049151674338846616053322922789025913858799739179660885648617448079775822416309049036761369623759463066199826545024267757427849764474222149859872701190774742567400548157781414927552930391821313519458770982247691155165138201933818044560975992815483370940473470774475828424363955852243289269074205332724163093381295230560461593491346283267325560776750406574674713014041621957266991882519097839630601306963137128205227361360340269926737606307780553197083306043636446995599604466264771025883024896593173787428638191120077117036564824995374555108825472023441439253941457109545451310757136800053509648482543130566535580768916966744531007166968840175707352077766071428905956283096321773073815643285720395487305788585386303295742462463491922940679599839903015981181247759691520322534047270137552411508965242154119726078520497619301542823532825521327215846529747388921359682802821254951698548971094642706399901668899209206199676928407904831625782155795423371591639439109912719442644342974045412161749796534385336311960550334647547204379451702976935263420270984260894704229491414681485685417680503721984073661840079857371545975260503681586037008)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [15421794641440101504834462271854818336260046748922501727608043605723717212547824522817,289792230989302851790598324310127547970,233962301564917944991317063940371912260,271179956122054274515680266722927711813,25962603507745050016945417319388742,24015403025097441311990608369849928,119857585710319015125355296985217002404918193133129,1595459957349382108992000183049648198050710214917854794,38133366589275865827034436898887243,334986226631124636893911086512998192716,4912451970867007538901256017492,30994037522090575153807239197202006,4912447133983083493446827644504,34888101777375073651259213396514393,354244615838900884223001227105633670748,9024387452232821558911250618473614195940038788520923371101,334985658634503496242735626774791329374,25962762000337853134059480454010463,35537218121317955232211248051066465,133425567330,2941499083746621057438617540199,7441355054562144172710384457341656709353099885568120726906407990105705,305741587804222453913786512211288921712,910023683879583978578510155038466005258311109252365046873821845107,3049095516132774056459739129932759820211828,200727545178482882498184913062997464696,36997581374121425610610668426499705,122688149114,233962301564954213651421278147269629563,4516285765982884989921915049616,2744234417979515155211373306034811603392145,1030352034990390515285622339818582366780061172182016056879894313760765139466642256137584529493204015552153,125775394904437044038971947164248278506606804969909904390309422492614010852822929004660183673909581466,877146333777121417525396601715293208506673229153810952042366375582,927990703253169466154378442547320940739615716728247969,44867631694705819732042758803789477,4536115777825355249546074101414,54455112777958980425383,12187149899865635868787965109107461720855972289875268638376,27422946905149826026989546490664617,37159692092101738334143883918808746,51462777673288208938490745690831812222650038207939733232728774715293079211,484814970777868088527394476,21905774902143333542426947486848685,21905774902142890622410794853308078,21905774882800077508576728058009263,23853123972658047252902510973785776,34238985495089327422095739714639537,36672854840491326993900825301063346,3644650234838854561045811730100,3169281252668745956693143197365,2931508511770089520916028692150,4912451969686361943163406816951,23853846944154740722340325673244344,5159836853209985630387390551737,25962752096817538851015081432749754,5437272044353652465894066198203,5476886125610784634690838173372,5546266388730122256313482352317,5278687557543279717963870377662,5556111869978225804651614344895,5516497788721093635854842369728,5120233650661538181613068162753,5358043881839388128300522247874,5556114288125048972284382123715,5516500206867916803487610148548,5437269626206829298261298419397,5397713584015876623325587445446,5159816296010221388152397010631,5318272621038750063339484911304,5278658539781617894542712936137,24015403015424558907461287150884554,1845474441569089563684552131980195182093849483271172759877694004862381592600155851,265862395022568250143523103983798851276,305742966998171982208312261200453179085,29856974740725743968868964479964878,28559851264042208053658877703493327,24015403025097441167866622859056848,37484250253795169691344663130609361,29856964820279730161315023095764690,19472222495993072064118043697125075,15903191961205158444067850701903572,15118096982558695240985046016697916059064598923484845190200280355909000127109055944405,35374988619123491063346348387079894,2003795266946496588842850655980383863051991,265862476172011286936547585587996530392,2003795266946496588841817638312256127669977,1845459965349052515911020532138108984736270011303886065713290614503463545384244954,1377018815095212671564847581162046185396555404418619099,14274088619335996136739946431877354068587583196,33512935757381912815282951682393650017893398195119635485495112633570411146397435074269,1676260544721728074391595157167801099542558120644515551,87785096647756861970546294481006227891448243270061482319320800,330041766593454182076880609,42269591506855611425834572349282018,124843250435839911937461887849764703902711478242665184627084390382425327364058533684614883,1742442454764274234044086929946928127186660,11285505676390860841596344007966289286522083047,135576196840,212690516010896621932307325074059073257,1617187311504352558864019254215498318255859,279024442084607648561438371317391753029776348714084462874908462984120925552285730429245173,13247584656534095235266239331718890811175212793,4009410572412724119711907000581750304968303714878898014325230305143509424968865530,2766012489462455210824415181690031185729275,25962752096817538832985289760184061,350923899094260177253269396172833101566,889048991724709349664006518457084469592475979370534668,1617192633934022706339498453509040000472885,147720362285101186598278673602177335587137118411562874884662348629153173384423098655283002,4098382323618514869392529827014395120493112437799024829251920088276679408757512042,365738353192918338417469617792390497600508514319561072724740242783834363594646532555818432372174017193795600077363162,18457473107461953229604241578687670689055081415093040686303849164549004211019348396255164144556009,366252444870328537220419719793274008443834001680072635926746665285055939521474135873665351706729224828264693831172038472940656639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 975332714842076923267942029835563961054502514541190391116553689015937735588898318215086498055853326325079004572975531475529690020889406193855743189892312982085500935916096034373192424403977757706502730392925033844387058992976208193208556615309136449079408493097775517858785635800740134370017992549602232270131214997321913176556106121065823064947881105233585614747613895045043732029843083314100888429644701973127086604786016797926928900600490919238933050358285888428697271392488362183129187585152070968798770511834314937276234033965699358040982158220132798059737265855489518008071467616865163133488526881163237061108182910811850439565895268942736212283446244904896550813251083671338572043976619426243000692734845852861097859682886154920925895256676993732696753213877426111240323203277747306702335864355249130042586586534451227154593434407730678052166564335585377322578697080872724159780837087147182653861182813803017858012696812815887116699335440667045504636637092971551647777940530242976387794983136279943656394310331446252959010212255823796976490723205901327933091429902485578162051799224345551925838469254935582064651829438725536011593752822767054367110078583614194110441570561284955234086027197966154895358584804712832682123799800085485762580233666359425820965626706915024620849286898762600552861568597968034367596296592697512772776508242594921817010632994146269695788690951402779776453697298891916433341735537181094897630530405821587138688604442991934100391594825919322064491877729885147637839229655444697034874257391709266248665127158199835138778215912413546956527611182351329149977732907483578849374516335653754382938608174179506960858089778248886101170429996649259040315439979364433177019312589977443735673408981872400895516152845321573298431183162022539755777769927060305753066985729136062589898285108724366616258542070766934101608651107954542749126311489410704145150045162701893647283341754589839968656111417901804779988496929325231468996172775250535018649733725891130883468448132745395890796494947394316720488258620831200845548839634193661684488967164180058979245859338695705869202686100385097902662336928925011400930586737299706052944270675339927851517482137503489531252297931676265073059152251872628322108307927345467762984171835633083893385033197031043907608263857045119992021546093921063235093837633516377831439676108769918862321523743359953332750067808826135845721651186783896435457746333282474797434082232860724075686443881047430906330577069993075658613270766460369696295226239986675283240304016933180406903059401030577436480804661310267443585924268238180652324737506253819660965769326431353654195923784599480779845850061488051612726495998245949504838821444381322076593616849511986007224779803185602876727415053276300806769596034486700267353345271649246487720726548004816196804036847289466444604938476933813176349553345853372714385459119993772780644593069242485042689285975305357923912295972511395676541446995715767347639015185550930040208084742647502417351531836250345532666920521640940610616022100018872426271666167867685802515402147567273216403364983788886686728181083338051055459466960112741764527723011264377603629846541570860573797767357868769592120480993426149107213156801368352152003513395680991450385365)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43893095500583696027472894103885913,44542112798441774127815972010235996,21905774932368840270103697900542094,3169280043742926342063968491996,60668532072385669860291103273537540895378305117200869914417629,24989711405600417246976269611571680,665273642082166178446395099400675372067610361357241393234284572392471414044102393690461380548924570442209,388070205934956382462777828,44542201954304300019425623144569317,1034940113996385199349256087470016257292594931827811866110072107608160677515884585206328629734,43893184654028370315877685861259751,25962752021863399894898354881599976,18057623313675960514227063895476521805898853501848327998320943326081413834349277152331474048162281,138898966006805054834368670858049614497476644436814018429993510141078954763078084399648342797484071403,2703710616775713404783830342125,36997412993723163165631924591139310,126335341702677311527671370747268051523084046646710921502054947348919958370185196785146351,289786876145961771415217476801295686128,1034939119228332536035125500087468992637481845158588465927598279456580352345568082329186114033,18424713496382754767334299059735173455453726612057405874551768435409686135372746556598837895797234,10385623761770341198625959405951476,103857738483290886759622513243728103121803664136643839125428726,92605960047875332125427855082369679389158048415254518349208059,244591987919657472651088220817162934780,15421794641440101504783449220023668999310815872915936991917668571883190869961529924093,334986226631124635565961692585094027774,25962752021863399948941552289356287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 59208015001034900727581775362551984802607422579953131474342661423339780909420580348156902653206232626623328838568177615836734185191056326348586207648163442123376330143464590046753889744634633112994962097556705841274296290301555836422041659105892446014756667620315362565494445683102107081459169952451717531927661281717622574213748346566034151985888825622374473249085204719135213681728885800934415062810695904441000075260672174511001095636523473484660591098167146672530878221758568150738418049726908556196247844447987842019050737622057313673249534814037669400214088389205125361201283504027439024041977859658488082792708669739402453362377691959463394545402654939661280569628522615005915687765706720090696533415426376365059725590075276240490208121972338559553098028987659326950209942675305314219465895622038023835481123086013134414234281977096261309688471599315852419145355666606409696216078489644534914929846753383737219021507298938958326709656597076062348361294883652765217891685147797435629774928467585487642661573044328769721665376252236518493895330964668475580391630337135910239849095136550290973761242299352255895169880678664739158583247617009010222695645985478690107934191583966397746504192588036720273103478824257553480345501587763934008551200310064759845219601040287488784477369473400120628201682236452906501916412574673459871581455835571042531683300743871695269358180440049937786897351922400151664854014352828958997564155562709317542713440849343086522846345907603674792113068528260971746326878806959513541673307825179960816958531945697511906114268674798753005840551646021422367754240889994171103522075323135439305685065815149207152181070742004625299359830783770978042728660507762759548312045617996066350887739786489541887788116785785301680036019189501226193285128648688651524704655607434363776920576641159456753913264575347642551969545144791340683398406825217069658059351039960549913687138519389363572165289971661419714204334920163734358470452755569167262455696598241672628515575657143304903839590418673046377955597939639061803690338790590190679868235809975830291991818737193418457187269018476001935623894718678492602458191606298740917843886439064127844469387876412314928802242602146629299822064679904461247385523704262854554429784649344926917417893974003141450288104828726044862511968292302491200939798141787455827561367363525514740174795153808980412086957994072432395216916709423092989183661644897165192164564958410536922392488481091756375236906688981461673642319183945471578278973761189388882293895586782222186533053414841550142270753540173677331377241777462150861277831849584875622618547348756247659891583237129622295474881330977643700352388575467518907365539509173753271557193166987774075158160733315766288430890680824321773800850583988732666302878018283503776617347766399798126060773786288758560872145120505363236413348)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [212690516020814649356227553649929001473,291121134763639718960558638954847083011,1034939119228332536035125446128081138406301361170055388236497160056531052990969462795015592452,200727545010118201452220840149144377861,1034939119228332536034683869207696416236290228953067874087762831413725658690289443543088142854,1034939119228436288462174042111443695882354346786518632528601553780417462867960624990123235847,1034940113996385199349256087404193664494600587040782898929705365927327671834451412663380777480,126335341702689977723237609832161602604653311010512947167479737003364758440428710252550665,126335463134324366259258347574961838342260071360399775337443409973943403973959910742596106,126335341702689976618917729743102310837309740199020606969034270998431114252005228800154123,1034939119228436288462174042101570668538427110533588817433257450750521047674159145810031581708,126335341702677311527671360874240707595847793716895826157951917452504764568706016693492237,1034939119228332536035788148626473915556922201975342136525269709859238392270382607145593248272,1034939119228391824299906885725872359244186391794268013104629872146750945152594785791336815121,126335341702677311527186016010433896442354203720152116697318126622829085351059551962831378,126335341702686358337025411311862451219723039141933274566716987297929046330125362320939541,1034939119228332536033800310829497350159113888044498199349626547133874338772378258144046127638,1034939119228347360137639675417116679190096435383677281276282142228830110624816824658632677911,1021393056021679296454099625061685812166927420051527533163601763474068384741636346443928888963485654096414,16554942617142278098127565500672045870600041603691020733395252571229752876116386414100619906554400,13350953913624916347504920126141620092172528934612349833780826313803874218214953069877143982840353,8478221264719046533067719372219914362093381196321902276086370647466727502325924980049276900252194,70348208390673561276870544314584825781042162380913859607371179296645019222777472064853744696185892298888957958691,15421794641440101504783449220023668999310815872915936991917668571883190869961529924132,109371014460415314718760277629734521979910547666585089227534701358270510961197183925898222751130819110,1137860329527747009203148277653650624299229943859375669382736349023767826863480298114704772322974179301927,1110983392621605209537421403371529968260784527250911848633968776560143506647355633954747630481567529605674,1034831524474746124701383697211957851574068108256833747211067919930876183547582452702819027832167017519660,135618089919629542179861006630291217959195798430904556440022097430984038813089922429171497083134581293,1021393056021679296454099625064398916222396257837897325740085788656999279472576697446498639164302637177393,2765985240045063563446242651354296838134324,10073614885226209980818582473467093375623257515242135684719878782636887933199691017730278590705200979726604853,1595471651057511637145781069908116348316134054427728439,350924061353539424318362089001740212793,24015403004543193477223899436587579,116933333969616434252208668891460359412122296523325,271179956122054274811332581657615800906,343610791872621556206735088097146542674,29856974723800044570458016686971478,1021393056021679296454099625063494953133318936956000230848268715601868489034293425530860531113221715958360,2236864446427763566582714950184685493441275755355209455766518531157409180821164321166441585243,61953432080908917453097070628487261271393595727234912582228362253210786406,124681769533896398492932083137412724462143259144083731918093173187997212169464815131306523073250105961,1644360053834124854685791491456983064058475,38133366582022162164337222778853997,116933333969617100732574493059120497116948065426035,1030865047275685799563770858868676101276729141388942783992491720390815713910637654612039211636,69453588600578429198890757097998844104243454077270825899327317420878723768221262380882588264742296182,69453588600578429198890767954169777751928669160644407026597273108375092633352498189326691332082932343,69453588600578429198890767954169858631768670612563791027642534167267113544785765811044134642913679993,69453655358327910834742108037640085507433706076496844833734092175262612717069546789889847387204393594,1034939119228436288462174096023109507397027905909773960655076148529792628620937687880600689275,69453588600578429198890761621789978466039233386025548365022573441564827142567419903207509210164402812,1034940113996385199349255979610483534002181280653891887840861206999790156965991702431704324734,69453655358327910834742113465394349386469564392158460464829142980593574710813482521744660316298713727,69453588600577931875654358167527770649387191668323177239029454368626357173669929002978324868563769984,69453588600578429198890767954059349810380020140045450932800840701135874889797772004444090944502143617,8478229413858387553069104985049998799562693550189295827612624041713398858813419308175995083987587,69453588600578429198890767954169845151795337037243893693822780224672348002232054484940817030024829572,1034939119228332536035898589998628350879012924495481002637522756743406888877568091916009249416,10073614885226210041932646613946409657366389600731366631190657453108763539023697776135170661529933751113783947,44866740315001141342709766756211343,69453588600578429198890757097998911504110121953870312566552824537175979137100818676496713962684193425,334986226631124637189058998297473850007,2373971310124390039708249346692825772104344,69453588600578429198890756192710269229284851034219659159121700647614894242291799276829287505531804315,1021393056021679293967301251107862928167547367137750663803494563930250252832490663110965110465730534742684,1643333277851200350167818181110087466559919368892455582,40288013329350044785311,55769494365148910884883032924115186511143604288689728466891359794597501604,2297891170954439507351533886121,138898966006805054834368670858049708845771447562804857469461530431884858958204412232216967616679680682,69453588600578429198890767954059039751246087967236341135748098474979107025513570354303434537269762731,60628296754353761075049633641312848063612050892778887415393384592743635631,5513718867860701748975711668058639634875585567067467227844805399976625,190364379786527528689797573576860951731489330010802,2896567922458638741339117239191856577845939,196746189847706352221638819186394569397,36672854840491326993900829864467126,70000501414321100929995153394314018974000594027785231733924401585018972396838023865837247250862217914,36997254528935653899748888864332475,241810843826534379999763132,495762823700354841975536478584869113940239679349285687879953685547152112392894,8367251914929596776180131909746957092961173491447487769223622606233024313601462723947881643915774416943094463,1021393056021679296454099625064399578830485469732746879168649045280481763728247459365982248191560525322946,307070978049389141609337979003818416835,1372133491951551531699563201354615676213959,10073614885226209980818581745121898738871890389712970722732936958488188514924748637610432421272883628816505550,36749247195018736310992,690834965658227816947224275609623627302881573732938176645900493007741975322194811748422744014456838552055346957163217,555406625929409567760572181243700776639187,25962742176372263093368073793870548,81210161378834036192464308740392839219673754908790547656297453657206923187472773250600024692538579672,47371563053654512605913,696967412583814226732186496665067318254301,18690921503427191568316577568658971791379937527759420934810969432978571706917379492247763315628767,311059554472671179879322269065293732576,206045106079863440555609041424758807266,2341300877963998888197227455792690379528931,5538381737215837609125580538910013204651516394434029508252614482402922515799389168540907419187963147012035923249380760292,117293223019939310667490138593108784160215018871525,981873343343195391365202683247532067674426118112385772,539790583001399236520999231484900699464596485264178723111259183853,1742442458415276322546730273846432054680303,2373951369676212305604988639130021212592880,676059213334579887242619635572069772185268554348895282772268598036533357673745166294760970058506480213632529651243769,69453655358327910834742114370019965673162339686887396843845951592593880275715621402472515006205565696,348932653486757012514218377358037031682,676059213334579887242619635572069772133392793744880460689732050104320794581200109492798797051922924315712385751227139,304686056654878271126117133,388071239078751689385286415,312388539099347892856147217306880285456,330042799611146500409760535,433460250674467824648361253873574901844534049983207133027354911580138965769205738272970771495255101831386136298134299,578787016980509474368086573475050989660622759123475874807940471056189262624535892005239824355677519032406799361022751,2236789350437192461834159302069981384131848352264517804391076608830881736653021925230524013346,690849545410581676903903013505168495507147521970201799495657843870093247275822723237639766657838811196163769209494308,138898966006805054834368670858049614485958112535565576134908725863177501228198933340213283754043808553,1110982845775549216348176090208550974615692070743909408287752559802113961974556924137538369423530586839869,74707103424301795347335851066873002937228438599150179772710196068466032116238949622037479677422857240905799473983,568964344695422245558207349043442954928036424554715354674555244173207860824709285249526645420105412156242,2416733410593332912086616513368,552514816676287322310941529,446099678294150901181553498,18323798731628285133080829373330839157089278726371370419705158873258015304170505016575036816137051,25963197755236404044468907309570908,16554942617142278098127564838104396578705918009954457954800809135923291547759277118498294421822301,61953459091870243176747079453528571234954805664644718785228530631883135838,14318020388176185384215104365935133688061860703,135618023157811458661207276395134953407310200895154490624800631112479781466803587663465634297743186784,5358054767337447548324912798561,28559851265248772581945684219927394,29856974723800044444341828588968803,81851808363671560590140411176162909290930966698852,40891804031323239267053499924093797,1372134160297512787608385098718728680676198,35537188440981190927180290747734887,4549891071638355204385110300131858758770989929,82523053139773112329752042492987923975026102175099700402396085823719815932013718933002200407502711653870758828906,82523053139773112329752042492987923975026102175099700402396085825546782181658141703249372591271156021886698429291,2562385147831272908623788647991867666557640939632203237790577114999756957127910434032797190539382996453868361801847315308,150108392192900809607295967847216695558543314880954883048651481426726303909720120175346357279998614383,82160813492850396006149427157812158782620532791821707395767153,8385599903857517348273017262637541102176008930472374939552232188633040751898075915761013551960827544640723826,528259996122553125861043972448402215669221564191593622248404130675,5457581766946662542865886205843692958145383838069005266825998161205130774414667140711522412320156558489853222988996189044,976597887771782620334521224669063457011232882116098611936010942973004613013089201079400055247050156317557,403908746027171965239151973804435434578058977560423432402861238415201697622499389419076848777956782030119569319009145,11419293828651806479085235473206099491152141179,1676260544721728074391595157166590254937294052482653052,980554908393378670689491458943,271844407573464186166708255270979115905,13470592097883467783105317977890454580750654338,1747759363501921314341154154637757568359300,388070943804739122054142853,370205900027974678770231356408006351751,8386791446458905734865920932373270029564791327996053134216,1644360053834075383029894745736218262576010,4516285765835347066117178301323,13470597561013775813060389541119078580929076109,3179240392720226253803887205264,212690516020836410021016654571138718610,904041075565377933207963028057686032226135089380334483,2608766838508201674616624490330320515629938539731551940378856653691464363561556887,568964071289081650168515191256779386722131186290843760918210498518217242849611870212839145434102686325657,253903155390880392306702568941386439578,233962301564917944548541147568424262555,1845454536159117535561483920458771472020265016478293598027740687717309634548374428,36429148956981105958248067685850014,20991069220411051625568403998801120690287041303169110316472614104221552981040462529739983931708172819800318561015033791519648,552897581957288590581101505453429429561207645448266163172298372302082399749147877279390807487062699167435197137591208,6699956516394196972171532685811459117295548241344735850813690226187177,171958756401414012819394611612578703027920954361688310110844904046761068394231882958893160623001162017903202469276478017086200747,372204042496676520563914927684375878572,24015393153007870083274670648597422,334986226631124637632339300220736904113,135618023157811458661207276395134953436929282926936199383590076398512090556492833244870071838018149302,55661560480308426244298782037896671240598991612808452383251991116187966391,69453588600573953107556311980757688868019789616858771400679890739208962005504425718397672506350181349,233962301564954213651403263748223278054,171958921685603433697822981215841783939994967023846558219834388998792283367322123983557748414148157366867146278362119640047721471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3826177433538299919336665143566412489175495499291384067962839476026298081002142581173126024025328336137561195729302715133926552462597809005610084083853885427448833356072354761162547118370906183791590181812542887479422419680697943527643506745784892319678876824774193142817234114585342908100358114286682271199401573335405450733331516973156165921197886116901863419817014524738882753380268772656065051387901177465553894010435495038230676294713444275356244863932713737706851219708727425235411979643048355351674589767642067212479275909420847132323451844005251729249816234353756805857191413382373971934998965158930578213374713870271367067397870763368161839781157268782112221377601332489668950710488310563985174813065865692897234400058705766848213017093356630703241620864113183237859722213668877797048766451714109363782350203656614019844199718080276367303452600818648767298898814449178101500432169108597120854751429975577015504401381886885634455583624775406804317528314003420198461577122473575301458632504666483590768474066729873704176457209161904034981803568063346402769447828956525742897195725094697336489855436365282954552728443916816678651156870436694563995349186881091401827652372700966345832850023372548435227904508605960569455442109783485154625645010240213513824037635261344490424967775300098035304848417809658328872259518027706315110047657105004052739938633961915467313068637576246483790226640250949631522814542884075513082786561148536171647898332673579575683914683245868822068372476689197251280455354736122200218865736304027378663998141873531209959109299507067378060764972296247579494612941703318195828089205312319778468332524201045374216454692183588731622163424366348811824439469367939358002273897549654295035284995661343716062637307150795383811692869605154573050319282851184705951954146312258046270459905649226745706449881060433541265401332523857683703492271573655253582711035533587611297461357469821005921307000136768902763360590237282861347790349180036330039428337958535117324990634647703161853028034011416473141168282081791825176063447532696517148989508446391228380204668859931494248477171214190245561948188576643124580641409660355661053253242814478030239231033332264598381111578275590803573565949457881073663939546857978383349634882117056534325184943435376406417040909009116916121921316373312825691833851795429388364851269683203512346019743322827973929163196157704159580165057699698599905773629096208535789613652797704430893374859708303831465058699143621652750985561163727789471207431146311780113099855631894685087172502874104376973741768901153982500118940421805599544402877258116287784939329273183486566726073733345592687360795405342128935058394239742714684191832368977467722849777416518383566576340063747277236680212097717749952442554547462941741134431845752742751169347201702567575715998418705252565018536514983462591247580403670295458084171560084559587346089405385551170069187038813573630006129338543844947142461419036407688106282750600455015337287898875237848629503069817231791016788451535220281821704496363932040172011779630286521891030030597145581743850634622714358273754690959866319703391644402786274670753088385706311087828803056126545567203805322821856349631610869593099607340634939717307762822488488808411273769521152802329305337816411226474757284645312874134480497306686178891093103686828505290831185675536552539676986963968684628838015492196270403211223931169223207967411894795188884284247178129272314109818901876525795875919064803737932073855557369553953420138578748284491081565762525643921598383816476843043790197625545606248778448200496982388974897038867054819066542397612249555615993512803702654407601372608103545121582556230426560652861741666649686708133864978876577031073322446574697848439350405326618027942998078304773209081197078192119950040724329973209439940924879918770496985779907833534078225453213937757482823264756098408160)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8478221264718500135164464602059379186522628612859407095895135939264026824252383728381602466176062,40891843652659379212262995627088959,212690516020836410021160787351937489989,212686783750385253642010752775200611400,3169243775968500065764688534602,204715715527662235232439632857025092683,25962742157029449853411226125114446,3169243775968500050368572726353,123847450481120831414149500262008007347013707401408989817287104834772190457330577475673170,2373975297808347677849115158994580443405396,271182714549602470915340732974861392981,82523053139773112162865827623917372092586911156724782063414141438507745132187663569034552201454484551836353469527,356243407552692432836389369606797597785,25513157709174282682218376104739414928141933905928956340706397,233962301564917944548541147577282632931,38182514128554406917175146092370431050492018579280433099496569139109982124386570058643522371387271649385932496104,3248480404210452950499029425386,7405826668990339655455143555888901741899178205972399234284,3050580465614672569824460446959,233962301555014424086594065402703125744,1017796326450663813898155357799849828476367701811502323,244591987771101040273813874835413441783,8478221264719350141781088687356975651062534841535891665709092440838746912581257140147387289083130,25962742157029449979516414812232955,25963197756447100751516811624717568,36186334459216355199008117359484162,14274088619337862504664399796668290998189956357,116933601937926906882782451130246118097861403417866,24015016766041863045010915011599627,112543654968936352920353586962009383450412436823309,244591987919674398055266631612733234447,289786876145964189709578563828674338064,265862475864987647722754664827483332009,334986226591503298392764623382986366453,289791906777793382988576456890967006710,289791500535351403258168309819045748216,8478225339786434884096928030420813791796495102932520405897201635909718248736619348007599665683961,206045106079863439670147307086117805562,265862394982954168886102676221156924923,233962301564954213651421275933482196476,29856964820279139865489271227325949,29856964820278106415418404123221502,8386791446459307148279494483589817672493698998503160782335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3199421490291024509162667011477444937706427883495327955930819252429137276494968820367885218700816222198888412203049594713621642842158677286310506754680670921438305725650654684719040384836472419921606103076843924129589381595519998803558566968256701304077787760561548126408412736249582847667898338404075681605846187824835300171497050177554842069240858586351159924750429643753561076724763293161355429312988665251457796565000666845168958982916036943060343107721267336214093222845621182307197895186623890744959000215996405443883396834544097325711141254337988489509694918380381223234459560597008322208351844235413104301643692793187564440247761465860974620980396884573048144605574378213552798055438068542445548401558963960244811234556905889039013584783743201029247425532499519856264488509964249164857599139510240171786414926579653512589108466670439625855365755534460678965896283201559927365593423262404247379639594380872783986832670195032115771820345193689535759681980726570710203342296397384586594559019808456432857122491636249040198809587922862986806551102617851037898870272376127504982914437074701474919885189081904826682134388414943058155280305468101230214322196796772804905809685330839089106835745539368549191670652300605106780525299761083383822506854064907207319316419158342008675534561774554575645359460709233650506363592853786120963714560524937468889416770587113475979005733705348515751411203472590839316754372487123801692993361452111895250837155213852201214665167478651230382329760167210692204244348751144833231295445614517489508158542464177739628895292980200931610601502876085854652894557363028084108594534835476817583308681981250397248444991971295347437855530579098803806028929899337796786142698270175783853493910328841957547662333103297142330502658952074734358810070682228452494009327078267209068770864851693768830209752726282861791189462039840154500611215251602342153884831316353259190949937106756268640546212853297676821926777480885878765619650964299765370143493397855465717841517828628741893595200589825057341460896729561173019526820159760127196004558538370922003788726459219697432519317831168051935931637962454372321062348015214534548836584439380783137032470101490905051897988001753002903636304765287344424065737510538039267918215231485244845428430544795731109678857991669937524298195790648042885737984831334312260554837920943406340797842967442376877485739933760515998370213751493222790493251534068878876584169971400761602056252067133449677350198880057302180784423774449820287529677368206669777716704847462423186223892069771917107497869022300411228260170681851294181337372171076679725459551878774449930503039463654711395615276389590937256995767186502421510691936411312668909962216313985861432178850675064934393966817544955497676798385143557260755643978668604773601379080887126226599028943748531395163545068084672002035316834373699819572397469896708130208314657919327038984224074415671871875753374526337065346776876919371229224)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856964820278696837386727805328899,60277657795739363995182882280199323651723637071840094587056625741366732046128147756514043494802182498752270736901,389921174840396348366978742224573219013381527617549473541253808619507535060493,26611551472499923282298785941790223,10147006840937892269190128013793809362245008343813779054242372824522039231748200743884034128512802775354351121,51462777673288209012044545341687970045497733218079768151179741880409955858,2220638281193688231021144308893736234057291858216473443188276682902367478716114444571364335124,37484250245332836636206585845587480,40242766921589124326005875112582682,74556796699004270321144473087275142546153773681578990479116763025667498520418964777396019192410432891205443493403,575683852328296263029077738898548800758646787140338019748095955666501870061683006308848374551560040062492,271180036964453118732646767208907841054,35374374528327423139978554136731167,312791155741088583961929299979234884632157589039923673654076373938952909248230274264046979419568221739016410124885537,289791906470745565996116862691509181988,233962301564954213651331188545892687397,334986226631124635565997719190605930022,312791155741088583961929299979234884632157589039923673654076153244628516195708339455376090879950684228029209993387559,312791155741088583961929299979234884632157589039923673654076153244628516195708339455376090879950979538083769825205800,38182514128550852534415197751371445877948924443350057819101092925369691918421428156144123821654968416040560729641,312791155741088583961929299979234884632157589039923673654076153244628516195708334138220679207335337976700917560483370,38182514128550852534415197751371445877948924443350057819101077958861327392089557248835340218725388893093699362347,312791155741088583961929299979234884632157589039923673654076373923986400883703954356435001803574898462404524703325741,38182514128550852534415197751371445877948924443350057819101077958861327392096203388794452921315341527710987034158,204451227295577830261674961116114118723466795921505253547930173178132142680143584672055923221550866208496325244739030643426565679,312791155741088583961929299979234884632157589039923673654076373935959753894976585087565931922204562945499337934872112,26444801136757774955756428446136271485311093953541568783115002094608837723582838906620406540578992519311120992611920307658290,312791155741088583961929299979234884632157589039923673654076153244628516195708345437469999192851428943486748236815923,312791155741088583961929299979234884632157589039923673654076153244628516195708345437469999192851428781337367757823541,1219545425718046746254655174164083170995666057221438561489887392738086326355727938612353140158107664019214456193098472386096670971400168233082422,38182514128550852534415197751371445877948924443350057819101077958861327392101520463116104831122772062399472180791,38182514128550852534415197751371445877948924443350057819101092925369691918421428886390102551775368332020879040056,24957425206979715608114619276869399258235692861511871770987569968033708823259714925788076564562813503814589607678231917469241,312791155741088583961929299979234884632157589039923673654076153244628516195708338790762092987492747776125679853215290,312791155741088583961929299979234884632157589039923673654076153244628516195708350753814055051735899058294400923835963,3228125138764376825653860894303744077796764398625569314711978271829054156037247201632494161599365140723750394120133254716,312791155741088583961929299979234884632157589039923673654076153244628516195708345437551109019389261058781853127908925,38182514128550852534415197751371445877948924443350057819101077958861327392089557248815528340327346882137267740223,312791155741088583961929299979234884632157589039923673654076153244628516195708350754381962520637850682259747828244032,26444801136757774955756428446136271485311093953540663826120526002823611646257129075773396824850151225745978527218944929013313,312791155741088583961929299979234884632157589039923673654076030638991993996003093512483555835511081627010572780412482,312791155741088583961929299979234884632157589039923673654076153244628516195708350755193338137782872911776696504524355,24957425206979715608114619276869399258235692861511871770987569968033439083084761236226097013737802963553946985714417714437700,312791155741088583961929299979234884632157589039923673654076153244628516195708339455376090879949356026427105081400901,3228125138764376825653860894303744077796764398625679783095093029127034432265106636052483542427402257606037938953804422727,312791155741088583961929299979234884632157589039923673654076153244628516195708350754219723055685707033189426716057160,312791155741088583961929299979234884632157589039923673654076128724699862341486605721823656475003746328203255055752778,312791155741088583961929299979234884632157589039923673654076030638991993996052099490394453010869726980944613555150412,3228125138764376825653860894303744077796764398625569314711978271829054156037247201632493350243544154669418736016722861645,2562385147830997679816124825429892174906634969415054734574193655307902232561502406771072855405100453306055479800841215566,1110982845708791469352974325345197018005481139779748881494774386198394981030797088482052753122878387691087,2341300879343272075559443289185064362352208,38182514128550852534415197751371445877948924443350057819101077958861327392101521274412486558747599937476940111457,30994037522089836995798518816284258,69453588600573953107408111675919381635869269955772456584241906713913270088287518237157128655274614374,394058244478073342975324816199187509496675341629097816737302035135382587406890527543028973418400648162237138050588263,29856974740725743986936139547647594,101247837283406997116098532034014984112240170551460898484723309,8477339848497120253553735247538133877071516361047986595757604733955039330623919175826231283214602812924403310,10055266896298289408725693477879627645094964800975595033526930319161785185156352419837777308729440666627710575,536890516940003330119836499536526229303107389559860675130834942054437208613283100627062265736326083033064049056259696,69453588600580916422179081403691792918263601690658536994419367062032982970954403168529516120990916211,25962752060549764136460023461879412,21905774882800077508576728863317621,394058244478073342975324816199187509496675341629097816737302035120416079042364207635417094844866974563170967812677239,70273907754918976570601815698643891905279848782375396154385097836622352932125428376622827616480632440,297767599320549960002806853801306005114,25962603507745050016921226989837948,11539956796951374457588558508772657496882213339317005540441314526959105135341117278246052343971829270272556507772684144765785967255723646,334986307721145343909444280301251206783,40891873363220765035453339414568576,4446917597287732660918953352833,38182514128550852534415197751371445877948924443350057819101119863767871201624017865775757056100289323078326001283,66263461247825412300420,76360514105272211387569656696942975073081024604607942436366159807475677612241312364036920467997818411047150788229,69453588600573953107556336405651512364404761776363421670785453538346352414060902643835758203069636230,8478221264719107241470597560817077678531472500204829869865360376427422156534048738202168594636423,4660951431707867741040857240006315135614710781369461329441429363423627144005136684523145192455243824564903560,14986318988001863166394792930585851197494488231867199660568156072173344195054886942034941988609676,109371014460415314718760300245708396737429345573053407669191205903679764002193643212968560963627785870,69453588600582905108018420749681536914493617356669836058868546954167867833748039901698330148657536655,40891873363220617479515155763830417,1005714842826434665985611786923043622659136263583724943909578690005496277057407400814188990026991490145943,69453588600573953107615632810849384254854951080467714444097689014556222786651983625996310467301187224,80553875448591405730607465065470996180098329798038914560466586,1023632800763857098177858552549061083041798920562761569536452745460988924186100251500416519462937137815195,33184131783868959159153752777825948,25962742157029449907472015451135645,289791906470745566143690815281185595038,362782404329824254068637478582125142576503836547081006290611633857038147427999,40891804031323239249034695851908768,289791419692917496797961727574533381793,26444801136757774955756428446136271485311093953541568783115002094608666069115753562541945180457744947876588081136764727697059,35537247895951966520913191889477284,24957425206979715608114619276869399258235692861511871770987569968033561688721283435931336974860928440501087042669869629808294,14274121330313343125339654678985121838117854887,204621648525601571581005268208812286973050129784489,360820050377098394852156813496392093046721483878110423364192667041794297557271012302923284826394895541263021167083116218850320042,6794624082068899688024753666729987653301794833795907438419020385885867,5516497791230301218431796682414,4090931826598059928338922813259008593470210496803532255798908507931877691492703919,7871687354483501998499691075807841635354505588774858235568,2562385147831052732756653601118604883967652236844425054054475362032669911037556569877249873105421256831996641683434675889,136962947045409690824720576173552140155220308837976011485615755094744562481356449542483050051632288380204899654952922164686301778770384756402,30411136949499266549467920294332897724281522051327256098822894866255321495891506325488689361898829518131435678411372797992629,2902226445225170931660717053682197175836345,40891873363220765341768491141439162,9321351819491236741638231931339700018248325946526173201831401686496417717184079761611021380701630370301451963,36997412994932236667391085199466174,3228125138764376825653860894303744077796764398625569314711978272049748480430299723561321468845377628265421832374284558015,312791155741088583961929299979234884632157589039923673654076153244628516195708350754463191199092041342598991159860928,124681769533896398492932083136750156812851365020489995355269977254164844461853386585465624024753413825,738881566426278685768574874581084985770958088800860374689050304230,8239071324155046902229506901944217949023895645322982268748797399044431463828402767948224715766136429531471828,67492380610020579504373145835311812802952542675803771448618317023188534306679434012840988766950114459092338712573,164067832334561405467143470662664198411111374004223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 25204415296849613381499096957167190400510184824954469264759379860335450530674254828342834793479659601441715487423731988645875739236029864570635347933109590776923820211452877675620784638691028705470144395304617512299129712520761128894933460549531402932983055047616801067589931037329415534084864748510973542877583577963426683034928758862794685011325553132154355751993441315946694237958082775517463622406987847921336425425340296737029999654030102926070270817939762918526053173726944118704342447803060828445256896937977901292932046679110706445223797558438147709169013006156721093398726532900717758697384739339510879656336297389721014025669499929168000911699085789848895160339653268500741500174049585068976723162764065442506509160018528476155361209534896835403333469823029153313883611399357525854762722659695471994161585478531175005464947462829204404425034384287966205651371505008434295385094834883607278802046336436760072417627265992407406175470562473399825008296232324477844704810691433333852216614599916508290218813584439507234081915201387212096131651728981523945094924274513737186436062648472189715168599857587418277194358822990754327500491904028459026753999259438108121476143542820372467730201351465108556178697401321337187612485379941259355035243429136164619761377820600933986087137207745707872177342217853802075974109214954335846571420034278399200619884070226152765260583814429572088405207154045920599841818892491891680328935625197853161828805194088131171170200966024116827625540401659939839045040129602773677096291792856668946209179001594520864691008154467120689069466943563492351648490228405703246502189045654776761304488951865915698373724662732388498457242071937669736510781366038749668295239482407001249158287817092912174892825593455945086407221710069381703045122589940313402691373056401177606158791526258859083653944124845308073454641548089966009366039726594255705696993947646605321814349593639010440659275771699910254953772242180679849700399252359289238726018970568815225950839155327712434427209434462936575800343798016060059132142954671656521609460564175020291201827214825924603206267638952853251285835737901342473924978353704635291952248042632048178493354143274362914939222667191554660972919411474743083434831153618348553067969783768271264328994789093638014297802589580477033059584513963520928573105669940780116746750535569214183907775243506706552026705383599011484588227813526153105640278283233999855853254043447849089314554876802350183619163984556938461100266970443573333799756062497518587013119593770456777888079182419593485379192430412667086877785682644450912347294646351816304310824830139976534296843827526556633238566264920841954296179458757932600794055649546697080666739024924964042453913154716918056118581319853379271713623531241470620233373655260702256109592448380643911774720071586516356896933945073715364002207771953614560581194337271305958372709117140905264523347199766367533667681116667550891068934493364507026318004753886896713738448676571399152796733649999573208926011143860280179523978244967178957808785599986146343740142666932405374287339072216143006677567489283132014606185699083849823137025915823218979256883466554209135683937072341505838084326432921850988361123362629736833619687809960603020075611978757733130699940624413175646386085759114231641209331063236756013024190573135240577373520226136343483815329514140759106)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951431707867741034888936003067241446380687762039007878650688484089943907806637033787231831747591764287547,1005714842826434664493398843847701669162057515792478895705187083782560060130930397293924071519963603640573,204715715824816203021845010916611596544,69453588600582905108018449697703846243542473249416088230845510271664034243889049766094332126939947265,37159741609703309695206128017842435,2814864261346811340001456716493312160276985,343611360027686931152521571837562429946,2221528797427787056883158472355783287513595,9321351819491236741638231931287831494649888456705850627085752166398113489756159191139690290902710720972038652,1005714842826434664493398843847701669162057515792478895705187083706335479171161456017322278499910236086781,1238648296012926309354080653954045312659986116535767468641535723792613637972613181394054211560450316935679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5328131045945221995531324079929755036925948621230966712805198230796071936955120981722581074515254229016078069801021345571317773998654974786538864593164376785998744943709829925811758665374128324521155331285752020725012669641848900571998444069936513642743896921872833374131103119780788319423620006848159827960074391483937914380604917099450622195476360143570018611152273976638079188740174863117251650437308444719892782015090812025962743984879358330286917993109438058270261432438870129373805393584299965648461330595245206018129541709587087393015330766244615295129890234324197233719477286998365621648073093740063956714066282841756040572165251824161626005285148216756522089961186718311629474423370898707526884461699541932141932432493772756609006196967308469793525758453883116272782632277669941049328962113577024798649906012723848745519433425818557109725789559112567879171206647758878774018435299189350330075655427408314084142683071132775362002925171029760918836070393152659531665148647312745831393777161459002553134612650082809285586454709743761775776430886313615913275416879427654903183352755312146526266891292265972303542024219905874238035389446586945702501707517184898425371721780451119548642038578964459979800135020263169357678051322104122498777717446310603380520085086793397508618367965620578103908025697281009924259916972022198354717733722833227779337219990981085610179962396144957142945160986848121835812429887665449180072872690778445350706728155827013575628370585565017684656547059296631563382394069748324785077782398242008392105788811534306394293866261001528400581853792588105611652303265164816682464864458252534549180932367967619738724313539429481630004387839486937310323391162256905322946760366929430390130729830122774104750956617854274990160492284254134443646966392458406029450929050079912077242911568138618697302059608418628822155617236616503055479178042329276303326021858765651519511901310434729792226945258522082611515231802622812371817973642404175333793287282004854929673689189040810184140378993221604387790600419725150712018532525841874785923481535256960508318712626518701630078415357814220506405640415300332298095539435956955874367844086134777227143517497031706693201580736986010188403497256238345078581663914584305124007626593692055673057039911796498529772188915521942497292517547606663958232732479408334893525125155889058580664057771619877088386912026731448239350017485266794389483018781749915122333367047030133120799823052563084097269089020259103297394750586214251547161406320176508090246691841896291141894913446877492714883790789046000417209558771676577717970520855680151846822862241777730854014154393691445199450412350374169382941412542700204589901846159195473018730966749428892522827672033753050355543801950253240478362533652496)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [122767925149711262755541851055627645161383974095761583948387095178996030172260915791846775055976604164,395289557171710671817840571389033824886710179938725529833566755202848311838031028678427274763160061560314031566758407,3238212052350653812332204328569380842930864811878808469058973034940541060810750487543034119852302777054825781450703479306,70273907754918977420541716171930537304581837792884517680348600972813607677913036799656598631111303691,719027515827675732504754044862166240135764361177328776544738252369013923858815842065690633121437466075673,351589567945808242166539005720963457562,4526148175439612583568310772251,312791155741088583963364607773255622555261703421694773479344630227745467173621512661500440944126620582824442792616479,680964172701214031225265799256849413617038610555463176040152066599771413290045132898129117125991944512187515318608441,48253119771937337701502528248326492186131086454068436787456231696310261348816562324609657748163972921887973450347,26527433132856556030625429344041738210827157475902544935761466398715415923006188498444786932184692608596000469038941727728282,217312732224360907002883517188031292009903395876956301375387312120398476121588990435156303939509949539318319140024650318234100562,1229707635369167694668304958140130932502994173678047978344492559368620630316840291475216774515572398662486,676050797387285203776615796061811963431700219595109900844665086743848767824723474731923207165580859019103151042175924,505896225804720030301848750374355626075889759770701983632693808795988445667196005440458029609771028707419794954057443689654530404735174962241716754501663999105559536639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 310226361257419178714570180814717347016329339655701530410990388044083846186537585694152429582230591059596085866670675530490182505900297538301932349676074380823108232445119703728100611727603225946078176482712726613260523660870149142979483745448826907267755166288047653860029624765314211477201228189584747208065594277179485877702351473698089579248870311748510541026417327287093236594277830474733216355395060982668067988633182120681164844963688113388634235883217461942374474325910742466108803105305810726588059922510226997428315519100494050320018996993290294062892002217868897087239924698920567538075451460102327981066230067769010206659656687437146242551446554766521626775461001624810294290830280901688365729844965545519184493120146637938044927215954218503361956116859467535133377205726431324695831463327793922751151057060376608901601369027614897151333332431607531954870789847582982876673251843640954357956230611842186038027423179726559854452232097835412864939231993165388634081430386743649136590773194483524661380451342667096329495668556710500846192371955520043043562492020954499082848519964120304077773007478272758899217093873773986750290697413849539291159087204801996134951578176549323419821061641458348656808058317802009863561236743718943130970787579008981471916805494200723368629800062561010436909013516691488668043885016411101419461388368798008350467699277904227792322247921810888702336909034393731822307974742070834363431555057259225713294005054721759844482119932382387343696871573767717719282922972524709977013171880464422973928641820560971175829993239945603739492180529740071342691664034786514509820705994912206443047815971689472271613839521564248469142796596556590834780174831512758951940996003479612975888448920752602413055008241701360898670445099429904496648892109677137804971767381261842648982948846035442170766197108857269413640862498008149505529406894893103743841539981781178617977625800184963332155768733787444760392664173665595329712797988656104683223405534303790784686421275801528062132843195131321277697124641710315343641480937350147075765962537709222711264584928471024986182921991839654005855942863125681877995182900057051614206496657094454714021941966151814284986038670771343872509561654662400928572063880866717630391954909666948591423984144747168439030792381930218782231198813697762204315330365205529670261017051118304785872677749698572378430901732388586668288033144560690291152649863968370978518969788057488718598771212636201058551909256305027778602624495958804957278258205292235037083571255623601875759725782332166942192018121848528440829150872696826001739091409448502368909296075843986263959285400274606249936470192743432663381532910415264609980523234102091780625946783997887959054755835544952330101854221529521465113408058295161)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [82524282461751064614668430694072206193997244973471185964242753962634827737948085964071563860122210866552115405844,192408657632741277730425799034811609352356188981230691702096593099141596538258521447835056504582199531352301136014321932483765968926262010908,3179224680523241618946781127743,69453588600582905108018420749681536914493617356669836058868546954167867833748039901698330148657538236,3238212052350653812332204361993070126688007078070317342137281598731723076526797226839133052566886105896436523449849062602,3238212052350653812332205730473846489137116526487111883624045325770289011413752595790774077110655156212416301400238171404,395289557171710670450708707336218671193822846801431737028336115019761495822718574150559748042866927215018204066850185,26527433132856556030625419773885274065087097262928710005004634871687569292174734889589731722306172244850227251582450454865328,3238212052350653812332205730498303353934040604188387116429643002322660701246428952989522197413638700455160129253244249551,26527433132856556122372095678995583171228192626408451695266472904487777673500062028140910469105727024910776103428362057393635,217312732224360907002883443269071927826691003102662837200421871718231772532946315947870914574681553239668241678165762931425388027,464420176070133787060201561455726630150451158300484186319903894091175438453685733460670211703874589549696836762244398328097749354044095374954307865387724543206069741055]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29800509724344422212768491678762924552255731537874852857597237987270150727971133343300451871876523403293613190905496887396521556076878677045844039838647925830675462863810355392255654501069443196519732280619470607568163926081709554447497357789344458347450472278006758754648213511595548295031191289846568205287363978753073501128568635614944789402760507266161150117275598805446140759207588017588554231846650535974888556854265149949154313998571482652170329262905398761049153326142935549101795386805414522498338676320504984925248546107033547412327291310840697274627806016164725984420876907923366666534315976106862090932530034410912591120554175306746148687024043016720060914983711704827968692608255464345606941529284724677174349872459362671899056077688930001879271528422176131121088691942604548063175392742924247692224102740256513815126850800765846700325376221131326186282477629051434923708758040938537728307779193583325319039873742574908223185348924296987443645663506310805456110750289761463751273713115751627425976605553512710869332501575762932470919600210229417526569871104901476499031976537238001403078114616116143381931472192580338476396175715088265433698110977012797605430204559229324356180596973968399621410915968420688242634779304086152372748035308742844203362923298187542734274768932322483850943497015583276807620602246277745261503119859186602841160231564716490167250651193348342787782690159411786579052086398559689995294503021863188310661789822959498373555449545159205585846290741650231948817000058871557210317358283282499311083940343299636140985678581750610569017619025341169558590956822721277279616940921303384947943089522764087098575370360124642289800517051932143774413179553782779885677162376746055076739747177438377284946311557216135085129889886540599129423909578133135392081311094750807081330638294264767444389484922486756139211987103374792874808304625710321392981423935700837620868926410201750426360183436095235837253114586623580816088840952047456954063975419646011217277286104637359622204185176778911171869009947041587985079841614207261542048971148505132091116908525714996066112321898118288933196917343715181015488185781811832550791961206563210359724395865150446746890999433786835392423369818008533310392309748554588802088240320589737628328242666258460379516140978597292630377661111571975339403486652973910941221294973028709867673644175107727236476317587028326495824980046068023027171899369707413536248777707117816083136957359675687626596817401887174441980871118510698681121059915504750325705526038718740846221025848790006226416041243240037041162507297659018049960352174104818768908423862024153902968220321143316038467395015105376247832445441380237793638644069366131216192232978453517281712647868765749961626680943713287347005528)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5890273409660319543640445282060400125262935028458987071378386879131431521203694531035852874977716822048089734,9247955383469784257010539352316130327225153557681927167815385980192790725733259210456915906709884058090972807,29856964820279730287382827313309322,75909557226681997960015265132429143495244788064191239546512329045890523137097629145090893564595858816858150184590,1131158866713344309403777497795119494680103347115168677867653327815111211865838192393372761171457461233297,1547539513634769975327450011969782728191293735460513427,493794572662696868481406274991017719992294546425485423317260412968220113334900073875845246552441684580669982242023061,395289557171710670450708536202316997428084083481299861945675419331205491357886109555400701581045794735959669083317916,5890273409660319543640444431935249496422235258196632698704124680712397988508339950244944893457972844449343204,5890273409660319543640444431987135208571513534545123432237188674923644576502033065298892621300456798533298017,3238212052350653812332205263149273521639071001380935719104613189287870353984776012902626347517200217427392758335911602085,3238212052350653812332205263149273521639071001380935719104613189287870353984776012902626347517200217427320680949859067820,217312732224360907002883485824768808462477472918017027366133688292525948435196191520344596798348689351008330222441292594698889179,978689539868496159129764573277209724261520242661912099810593197446567844984333459922704444000735642984430292264169407900394797717550859343210495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27059814937151404857674025848304179297962094337046978549124661250032246613603179458895375422594396375439368003508943674550554311659732095823272785127186582960188792204938822636995425256959107008328711127389569216719308431801246354004537317210110195100129343926028204747321101042894457914146689584506592842417137027976509129289056474411033382137215623942002846984160881713091294311172870176178371790283001307455525389196629042976800048200091643953079744278542169625311464233016677914140189291103059072974482050408763283630643913839995597911408416278178416514937481724250141724509474955505820983502410818648829683347634226597076334639576446325827218088051115331673208787643701133884439732795032896026064364493142868526603730737151207822357991994799257068541779484149771973190292906908935582334098270910713126878637642028807539257785729310647159459556669739863104847953108333815316042874608648276512025299762350349661111638013977668152723876517330540969943375093153175636358389251562022410919253985463938040778119629083773560639686997871149236613992125717460503877182769976760078179033776612595375803453483519104587311009296282875446535312011227598491194847996728147223976510043594527317642785851094001858042940613927623334460151397016681131080008304450365459580080668550885165607109872805668287777707478549799877556080847972377957085779039043342287113766566783155734653558480177687914852893823539590071466548492043193386873777882113354363859962889999183195611061376309896985038891332584835902960272574606330193498266221452344130114758284918182844818378262632910606461121299935583686620149317213097050230559746112082179692068615078999831201912486057525808626972206776122784749314957738940915245689499378438054565678668286575017450955388602231665652031719019334185502526581274396423316613130636544824860035307345050607049081403468774963929607386965799311180471796306617039944467756115279270417281141710269284691952441474465009224774124274691743964289486358997292176777207692694617319627001373298547477105991042207887150693719960729516547279145735694048157306472522460727211939140270359509131226410490629826248291643267226271968884395076983002549883685324852825642273170256315878559733804327617623031235822542601326248142476813310311499968583135464635278381588457738107261347314850004325171483905191703159527846021403450829259613417231871081512573506967889436285171287867116346242885779843805789256271616770221152599536076419682583807855142717611470616666104832536961752929927838073836683617668408829769821280697196747880673559724667820982410617535077660559402588717106387123287711104918585511015576363406756485586887269520397483958938232383955545659185402887535279612657547704161938263503679669942029176285489387270862227130775700232362548935283471340240927520989493780380680586708)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69453588600582905108018420749681536914493617356669836058868546954167867833748039901698330148657539207,719027515827675725542046439445220885793729889916581139978530844813526474552949357279272753651801762408780,15117933929201884467932107647419684460237425608422827008489809874866859238045516310861,38182514128554680490401978732378821927452218760756165497283561090174233746101231185614503875596513877473454729551,24957425206979715608114619276869399258235692861511871770987569968033561700694636447203984987334968005632261356337675479656785,719027515827675725542046231934940801562486892146443755237988478782970119660100821158056462119796169877847,247184766696366376283671708595578394226889049967846695316212691108562956208883362937743707,21905774932366479032794878293682524,679722789401933321912823238676764655783087092986385868517935156478852627973049514210263417257259295690393842459191645,1034939119228436288462174190335200799707760262378959790898297453023442011925575533178297559391,36997412994932236667391087615388000,1780225902381964550167621002085776535981693075970134360327182986293182612573342246686512991215952730903851727398351575211666059667809,719027515827675725542046231934940801562486892146443755237988478859194700619869796285171752381197892823414,2582562669242649678239881768917104334675130673672063713751805301494962309475531547271971823351531961616704304357285407095,2582562669242649678239881768908954201416131276604656087766434908436120512217586789879159538662989200689945642046089963896,2582562669242649678239881768904880129463469715125830384626123260657058131456357526656905858760378963375795475074020125049,38182514128554680323515753917086442188713590368223593619239226429372694415728230995967213949765393644307930524026,315254232085284384550766817494763712669609522421670766685988741238734343618790165884771371471253157971203535407262075,38182550829014212899740331123259987032000093349689528932922195732900015532633149102103171710320339373837667903868,48253119771937337701502521781727918059719339319623080188881669689217098820281607192012958691229699154305586670074,48253119771937337701502521781545792851073177219224380635116964791719373179120469111895601277816676877567598373371,719027515827675728028844917150566192610994275660528374277981565625883491346154152926679813197230747691519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 26391160462513762083192890327146987059331916722371680943032512779799044752858727814359364220317634066650025652475637001997807197491082298413885815237143194463451534034286923927048913890070284128293582178487436246654513666799721358343644842025167231490389533878446304965622852971233935792848976746400858804982217723338386493051572696721723211064435164047960883485976636336986924544854987896196743586656644200442505648533838414231874503979048622965867289033206050086937097140886548075630470811758777592297944727250162950296697061304539155964287168918704929239374062435767063796415285963446958757969288494648470663016490967397278170492552297857967151450815146511869885682868432791641863083585084134836522272053512193334385570775766612843799781742094455461355753664948519956843441896653951886016192998448388017917905554294357881867179544033833111912228906404459947706677998697428560371720870030197382591456312740544751792957393622836309946185902783146845058006379439975878440898178291405508998821020722377630604742981834391505571027820238338508940065696900411837641953376807106780276164304843312963401142002928492104026274260392882148844816144620569791211580305412387152628803830884601535203682241007379910194971084221668615251063201681630774736572010401124222522210373489453236712123147369822647420913190669483955771283221658386444165166590656653528706562723539306407161164822926067596921636734859507950555201954767730693149752971981121191406179674968804520277097111758687217087340543284817340681097360944330157582610732009519034795524052198361804551757976461043423155370197778717471001009226149213622196291885451187854090206955505543713890446585249032884948990039910647718756099074623484799510112538225166411810808633234997590688084032647466874706120431307481672604094743549839988136493032464125009669873301983628468627454809311399743884590882236776588934515321728632122247530365841577504109425712509375868082838963897695923395698507435774009180305720965332307883827808904838933745687889401126578163799446125264423862470740512212857088003931623161487126869325008232171703893343524238800691188198841929214546795079799946463660377151609048728119677837515850551660563120578376733480950141739198290977760837332676937496741253588869308961932781531042217803099350858321548438085762761254603165276138036917188590989357377970939274469364494818190134984001385402022290418362927687640113126644810589015765885867064670512635350270285748683057178828775003892238445058887114346284272265952943384844886349151814933391871727111542740662750196478452095404357107495718071923863754677486911410627950504879867691230969629037416577677414424196654809031021771817812977132913819796758712816542608077578106865619404255867085785879480031978678017197643581021427136306845201363913568440277247743671116708433608791476877013354108435976017630697405452900005870)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [74556796699004270321144473087275194405631115147403483034225025471383854023609675145963321457917608060236559657604,87771913553183071965581815421745703315733263201470184965574765476436782185070901020270564223607745483,312791155741088583961929299979234884632157589039923673654076153244628516195708350755193357944823501477861092206160844,180782877794034987967816578432097332173,3742625602896131903960127564704203245108975983322181499806427663544926404907150290,312791155741088583961929299979234884632157589039923673654076153244628516195708350753732925413320997228693433102740437,397742645509565734193310681,49455573574317540314181920926190539658124269811879421827717589435464684650283705813981732439319356415276059044834,397747368290381968579865574,40242836255903469112285819234069483,25259470259243917884448566229542552141631302504399142059467979683106069252809211413258790315032631594777869155329729171850521855681211381,200605775007969141453735516523930830495473039322105,1110982845708791469352610008228941783573923264307135653018226137376500904288135187623062062384274806516732,4517465962191044486189714935229390589464755248573676931690295617997645704433698590644237905413114515352911964448361270558487409169023550861437826207976739941375]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 19409266368924013097748485358438211486099452253911945168477849093404232965794613013678415329552960005879515590484857008593267272190898384482990550683884789758997353278743492183729911630337440686239240457065528338490771181345739231890160435271924906424924829004242846346200228270931175968918440293467981173414255096055102358525137715217483328304969157429188730074434651314425886401526232402449664953122276482413189535424179100288589918345019827330015657155433898407678266853539931634611652976314295697690460749194628079724938778112896262890814792077991220203892540817098608156665698564560421799055328837373927501930961903945100516579284810836608592941883153653452782611395471984368233070643376304943045390088877758829899611240069933782105739407352948589793909373747942574294791682783759655482115006050837877441095710153881039456074540522603684705643282166447746699710643525806762707365237317147057859865837508631008564564229870134851846169867805528902033993108813475760949814871207426501518248149904608884724156644493127872567258906102656616675372422226697933309861426694610216097477181392866708356446813699862288493470250001462858941093776127679195856450412217578699105151427907772287780758863357698581408696962715536016631327458597381627143879631815680115179384919792370772767064801603505781738344593177635074176619572109770149859121266781475458291739500750968770632704260482456054294312809344162005691768117175449394413235343589662804447412121763760789735147686729240552806119607067403159892405250659756999433134365540993106478848363751144296845881350275081142999961047025231127060664413119985963330447812931659130753677210637440019834345984169324667794320461443384725820837054782586536378343190428226258210868437497829751807625675214063685428095439427228367749351234350210237784010154176154624141521936658271676070418731380821232731801399166099777326558604614839397917747640043475645478110570759592198387405116228218031592851106682381328787110953549206967837543968619326612070139016969974341146816749902138930850572019477673183051934482234786122965197300012596063243323485285489845055366350633218074573099332577794404464041983048901749584330234825632921989262993698174241987290567940094316041386680070749894183576347287223154949945039522627986315576576933984500210383306723301506088882431395779453339280119299196219925602515721290547439557785488542171938815201386832180591302084187302260883857652358248734289805878377029287059500299696603658043800759130728018029186410190927945810859981415132969862270078451315344348096706797473637037435078905085268955630881750200774316372857679868332158756050295618380473758119394797402070956054186286131121707518331533422748613125576794590265920080580618040948204587445401204016276963980071250652511800905509524512404938754043150749971950253113231844824)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [233962301564954213651421275944488283234,89959164277966083889954317648863324681086432632363397402000536082846735184270276943494077400630799635,289791906777763158809924283651164089620,312791155741088583961929299979234884632157589039923673654076030638991993996052102814194638934288253463164214403247382,3654487257295893940274334903577,69453588600573953107378461664069051357578621810423669436837228768464824501358164629552102399516192026,38182514128550852534415197751371445877948924443350057819101077958861327392096203632203180041910043107548557585729,135618023157811458661251740557402082827998356710719032823571255969148737948377475241358252802873535902,620619780107341603640916986545377234481529766506226183930054494796136720518111354373395817793864306262542867396406714,568963797815958862357076167596295142371511582761274311627081495313563432067021328117083810231213917056484,568963797815901823854672875275782434313728279521317151473479268905041682744384070916309699523949768060415]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6923499354022287567799173063485957706269797383941137467919480233317848249094481276853957682588314145632591731649486533911364560770707616281599265414261379394297843540337868241447868910813577932993631465770991720372017994998164367851046805250389302647865998402650037444454977212631025994119847525979889255023422111678987316448820416529217783410404535439554820574702289159948237343075440901239103050622708751449543796028203180403702415659135491142585245245892622379606180653705064951622047136549483326342398943051287169098978862524835189843552191037016948083257772122280466273492380811035534019213632144153011205226181334434300266644486157712915920449396679737965552965073939450244924932763144757482239599875375490134320846142208662419815164199349773821019251928564179415284616522488145327194320873284619875220650280906810083891211777464142838526927771813054535380409225128101330842574376499667208022394325710428643911079032906214406307855342138573317286122688597542098920143382058894400710310971199117607086271601089501825131575492402939948837913876451694724092889799147586034343635037839516261810450999310542911682310612256172201912166633564103309460303552746673616717502083297889302640816205344443929870533122948000849268360747944825806127450759734568462256152797850025422424906538807268123471192316724795458770643533100013263730899201183573408159306872264036062943384058677667589536508075568684734218168698852432139152793826116959040085349470575814828108114981552883385498022476092296139048865399052286584478386328870841406280192076906631018794683221779715484751759410701807793527613338083844926787563369515257857229035092273041232451744343071729159957475756343874428101522495890899083842403574479858436609125956267179643877896649942915829709319373337049240975732713790268339231101444726181157150443744375452240265846360209385517374308244483854354436191541284998972351869144865856736473939718411083306004741043927935486992122217610011353883066793308188971577881548610998294163811837001884670105806303188789961055836767722710300853224170817951540909176224695953143120624275378258411360416478360551938390712282549732252928176119977305862243099706264518151112507788745553170600940129670108398663327149415597658415357021139210110109507173554335068717838876883846027792581235725648501708705085398099835195323899614325000802237612701760239628245488804547024104929674464734586281646474997431971360412352110330906316320712142156851920182748685434377314828662499120568924825452054941211370722551547571488389788635203695101753596425597041054702612825809664138330883987258712478904619729689331651321644878919755072601360997400425128932932886315058051979729010957491927113152363203826422174494087443784113875247667896534803321728049282828257640294220212117925251157302008975411392649429560425213158533607743561508)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [334985658634514376574805911455626178052,2562385147831052732756653601020810245624351397722913744557111817152342539818572276016427672727304073052482660704991686153,2562385147830997679816124825429892174906634970320011729050283632311814026777529878135469065177807447117240973326509256204,312791155741088583961929299979234884632157589150392056768833451209938235690616440202083586502629198085465202632011277,2562385147830997679816124825429892174906634969415054734574191847379996808329175335905291097011316914561288864488925277711,2562385147830997679816124825429892174906634969415054734574191847379996808329175335905291096991509873932722780090539290128,69453588600573953107615596624496308375066758666067836769539121941554054577030161995765141136258215441,70273907754918976570601841028163412568197597688528366804864940739431498540998812007969329347477745170,69453588600582905108018456934709423575804687222602651273839751101038075846424302232193332621510553107,8478221264718500135205172758431873161476227787276523938499801168248041085047357889218411969490452,69453588600581910461545635552173718478242840087625809600789596198259684517836702796674557431116836374,69453588600581910461545606604151409149193984194879557428812632880763518107695692932278555452834426391,2562385147830997679816124825429892174906634969415054734574191847379996808329175335905291097011344720445688032691675573785,2562385147830997679816124825429892174906634969415054734574191847379996805406082847371661311238950617169677911558631566874,312791155741088583961929299979234884632157589039923673654076373923986400883703949039847646161129731925721486400269851,2562385147830997679816124825429892174906634970320011729050283632311814026777529878134139431533830458210928687321203191324,4660951431707867741037375977351446629561415754959647464801749467435177529841616707764422626282854930874215965,5406898473400205948176042695681285346762453661325226653662847104155445827567830357460372857078925172065751748522551651870,82372746414475587370289887531089017151484882606157260775211384196201287743322014730186726392963932455026101956127,661253098997373405133592056878286390612372323556941626954326399767957379805329648482930827576923426347001908973121056,656327848222824095232057176865768438886737356148133446120832863092426664583892497156504044295062811891901080474332705,8478221264719471491887889885017875077639001909999825321147682652587656871360874782755644571233826,79967838809715181610922052839677606317789137487296313587946713736880438098299307883325515731192482486845169577510,2562385147830997679816124825429892174906634969415054734574191445670011661834456649630950598004199606190479121452256833063,75759250501384473100697874334152494443545230490165120843680960269173657811642503129698974876452263658749769657896,76360514105272211387537064121321675164224327911083212708364081962697120936458562037417721698291403943397545848361,8478221264718500135176224736122544112620335041024351961536483672081630944037493493216433687080490,4660951431707867741017480194259209701898062065838630104870737055525064378917993597540738494829499658660851243,249136131856178878809599713446283443836262018203481418214176033942030612285878307331028647870225927971484697991521704664786644524,625545331550389955686970664329497063550835444671313942545411542240742951292060653675819459972493967281134446321970733,2562385147830997679816124825429892174906634969415054734574191847379996807233049107907113908358553290024076599746975870510,20991059131031532993053694569921676696835153669448128385631779613736933853834431317996680119313807959718304210516857483013679,312791155741088583961929299979234884632157589150392056768833451209938235690616440201921238094117156174693831884779056,312791155741088583961929299979234884632157589150392056768833451209938235690616440201596798768621243712248269408153137,4660951431707867741040359916814369511239684818163965938484165640868037606534169237972032310516051617534553650,3712296990905672186214345739054308804233584234781048723367726901401119909558457447554379972506175309145479431312071831091,312791155741088583961929299979234884632157589039923673654076373923986400883703949039523038475788476651558537642749492,312791155741088583961929299979234884632157589039923673654076373923986400883703949039847557029446903378341693663325749,38182514128550852534415197751371445877948924456834967867289239649650663536452202173016761573893707190260656614966,568963797815901823857101552320067172669634821394495389535052390379331241811783865175751095928869953318456,453161253772665061793743376349402930204294950534795986739224475268689568243419546048480711449232948157653198657662522,75759287204082110081181060800732899353751160860109379362002441502731137498908058748311785603165290436010715491899,1110982845708791469352306443961643988807052323193392445152236345037677501315344007507344194443968711339580,8478221264718985824664833452750145212162296030273164719437919617707343918258440056684343269109309,312791155741088583961929299979234884632157589150392056768833451239870520821411211309256559916983787186057875942387263,4660951431707867741017480194259209701898062065838630104870737055525064378917993597540738494739423268066930240,76360514105272211387569661173034309473867078527331984731743679857200687567119903731085454540311783578643275558465,4660951431707867741017480194259209701898062065838630104870737055525064378917993577733697866263415260274863683,38182514128550852534415197751371445877948924456834967867289239649650663536452202173036568614522273274659042602564,38182514128550852534415197751371445877948924443350057819101119863767871201624017216778275910352712103587341250117,19807763923187728292281343229233324659314060842444281802922982299228820805452061523663345254210994224912827175262065345614951857925500486,38182514128550852534578183509139895911686635150695002912849995282218671605982120183917398259317261217280397782599,9321351819491236741638231931287825162270008290976413400547509503778152764053872788921344383066085288222764616,312791155741088583961929299979234884632157589039923673654076030638991993996052104143747232504652435274875857063226953,38182514128550852534415197751371445877948924443350057819101077958861327392096203632262603582237838529947355950666,312791155741088583961929299979234884632157589150392056768833451224904744055142765426850827229968311158973987870060107,171958756401421400545194657351134343674703048021205769977622187799336009843202433204008232822728537269701325702806964869447921228,660021786303736077658208336875156902680963581704739581745953015608055264122705081506629546805910567372174475518914125,171958756401410318279095865916798375500473578860119067735095511637432201492462541813979113872182502800690421456378992108347960910,9247955383469784293677186926233128358849146304885660970877391939994553123579862952822612190654104481592094287,312791155741088583961929299979234884632157589150392056768833451209938235690616440201515649323166008464468082017021520,4660951431707867741017480194259209701898062065838630104870737055525064378917993666875052691825652031700446801,38182514128550852534415197751371445877948924443350057819101077958861327392096203956721733700336769890704578162258,312791155741088583961929299979234884632157589039923673654076153244628516195708345436658643371865374539771050788499027,4660951431707867741017480194259209701898062065838630104870737055525064378917993577733697866173323476249718356,2562385147830997679816124825429892174906634969415054734574191847379996807963799926572565367440588665753652025176556154453,620620080775840645785035250079603850812355253465152556493176566907585813746195623658913916345010188034118503599550038,5295942423951159094714264918759280930287349115539595955845904709561263998083221201823064118123956137083632910550933024343,312791155741088583961929299979234884632157589150392056768833451209938235690616440201840118359222863776040242072628824,249128033890297991573241203051175098157314228644465468553858406616916477943477454826128628325733765382447878232906178785246817883,1408686132440353327342353333590412292099879558022095402885902652216687638591444980250991218191022202267241018902878454697027780587101,6770976878200507004098997955807036431665773576304287194424835732514669604673524370529092231480784216167394911,285799435537612702230394084892914167392,312791155741088583961929299979234884632157589039923673654076153244628516195708345437469979380973768771221145585299042,204451227295577830261674961116114118723466795921505253547930173178132745159304545271209595208730611663639651546511656277925539428,244596856143638897524850922959207247461,40242836246231324289216501672095368,454392566466302389269127096352532418135703692386998031947597859437572247048778833880736533508697783772374507607666401,20991059131031532993053694569921676696835153669448128385631779613736933853834431317996680119313807959718304210497066273713894,898207095201900062386641614380416343812218531925215718029987606860073469354513696788526661581524470706079,109644420801013192059246756260047721880938887548962341536012471888192761663501803417679835817526276011,7358112523893965311071368105004370688509694213531367162101658475397721860952176481419196088017300706883121075,295170830042790309524488060665780208290521655424689778500085404386742596083750510600451495321498999460465300870021683875720310783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 71555624665351018950650822466467242361712771350185123553059959565402142695748061980369853299293998280967642035345703941047744229067873251790782203775315191633662826090592287807732031567630382025879221533757455683722253610326307810609882533044813829553861928154760520325092269458358578356779320332065218651136697768474652879580042233993275464568363038978426643206908463948136640519169680084348756684053822499254996046390579299989978403277997875578429079232769046675040336346056964617207229033446848509742670895512388491043995716236538895531965397838862021587145004328906107368765949774482093422487177550722851981702259629493374060356208721891391647419650370483116259158203314242657287234703754518197268921078758754767468791024791870825992433809732495679545955654638842800407077247176019163355329675359168656895044815538355277674052892340549595163011756799849032030768450501084852997544674648658598990009374367940610594341403690007061650422398447939654595266356580497228276753992746667058009467382398906316300905462007868435749364185004015299973668580091099908838162832167293723083687114999713797495157463743728069563846728155457109814665278407967517205478228815124431024010324483260272669119485702158235372065861915031793936014968556753762491815863759346856894282834703748816315172979004061981459990546056438174688652819604489926480042600655704231872984328919101632327567930899289229886219663099540778488814812119465132776687340569055212567510037992044082678523270441530596341843515075152495677760485195380888545446386378042133486016008311563681182347644309335686767243576055647919164970414774999945818771326923584090036749555665389551145330268341015229805757116263733564171971405674671467312165971782413653149632844697661964619075153488306780861788228144323597533644308667729120067713643248324880137785112382456025891993452626864890121731527114521922286232781480185300520662352671441612449858784902601241811813707658786008631129781795444248662961481636797573081850875194191977457847611072980038367296115375745724081866007994243523609993996562780013670361353257888457525189455385325223525305548147120545440779502838479448772911333244937802773036769053373777517118301302406605649685862211277022945415065100026638778872273944204599108558671318714303352169027708069081218251749807072035795453803434783452836739926157096520868570421264953771177719578382585833466434510969210973751138678336550887328914350798873837367891880111953521632025855313721298655434481382049205399863989524654361498713999709078605143510987887002816802389191502877979015864592582319153946616439509880106940930278894417640931502717563410335798972990303389555521555973203293572191205554196346715458599028209603033033980018094634501956458152434576802938350452890846037541684084340208681634628339173642351535320394279149405268580711427551623856236326575988546149394101200422999751707451854458276876274842699936864236661840055012790529530666890511416290718335054008542104300431897991930672414008037320673844775915226395753971968655109235012636072629868325817092184512722476003933464064689811144873385756921579189083355908148124127122891925441985853087495488038202622938496162863747194226687189564681238851032872651085)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [109644420801013191209306837692921916969264957510402309329832471540536312177064660252505695993838284814,5497683158753043024086370750015800254509473082316332059414105730373719910144478480670561706175695049524965217095890612242,233962301564954213651421260540050714736,312791155741119941210241117191395715124100581441154215517114786441415186400547423762993730254004546351214752795046002,74648409204485000419346802059039975123614246616110910347020141837977064189874645480929485161469424047,38182514128554680323515760381256324436786649947170795993648364216378145969537465594492828701372838442187431719362,312791155741117701465498931239041252343875667922945039134470165011034871793349954358214072560700911640921566122979839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 148088735964581889346676943167547327912835260844011697275669396976089476980197157188245782815487448454852967243559713433929516680439691853853058406682330333101085231710861196157844110215036778742190353281513287206851325272278057916677981940886669072897775541841801694357912708032215650601300343270573617933280593298300619534427472604932535849297456373732467066953712639991409067468538180816229365256206532609479537824993202844105016564801315462213311579981914951056344898857655789249982666250037405517819097172437880446031554522401917953390292388850138574748133091570602573125534399931393603839043114296492573750398145813333357325250751812109548315531915312716586714066315203041864752493264226845565638070705312423818149385846883729527909091493121907049995757599984723005883589783562572867607565294613577745802576356915906779866065066075542599291927451224475131253682667342842058709102439412695016377774693251676429899997077820570959631653223576519242909117239824833050347874587088199740270727588501513732366272987465189923943203942390947536346125772075306040997847407971868587636785613364085580274988391970908379585716556265385625748792506024151462875133962871724664107244682774885928642580850866706093059180176204578858492126969198491746511643937048464686563268772379110413381403284972833182106894404815642668341277828586350695839089241429968918898141035222308317284071285417316762320656287786873461750813606520130754022333031102907433173261165118147373116159028313821962895532509589910798692335054214927015243667333802313071806831436025361515689244052335234756261535581493693604944579533485285744555545863531688452905063622822709749184320323575283980375582764442770819914036779965275502860031897557801828737098183497423870392851351908158477290054570514936439597798458124497922479635167403022581940501979980672674708849980787902511836069617601434485095094977593380303577476509633599482279735256409057343528471247324422417939009762482016004094082810574511788716673249542580619733309979683488913905803865414832423512640512675347185701941786646610094367734614950504562812332881053397931392658102124413983554302594868419667855706859463903619557087382558771777013626897143988127053748216968582116929344679073121989534840961012618688947529899460075201418382603726823629841726731152300567986191694419008085745906216903314632960371115834095554767909659878439659999365395822062237436683326886486003987362894526301234726757327309789393702698352761620955569365101295040537401823700860049081010027726263531879033490129858571417276829301891313883642913899472595597151909310941318661130594087983705193562617472553744219854674955008965698104164973021254502613436384869444490564844494945976489320715387442435656356736268512528020566067699972839693116541525239473493053052171089112680444513724068675448415400749048617938275181143807106409863201976)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [233962301564937288689982695524008505857,2562385147830997679825694548046116670380245085758144956373945677453409329063960748461712403670510560563687656425661772494,20991059131031532993053694569921676696835153669448128385631771385811995868017514113847531982196627577213685351922328542491343,312791155741088583963064206063898521747120403271333156583592575278814213462659898985577178167284571423127628433961680,4660951431707867741034390034348182521399355183450691060329679390822874234546850998561800811932139137051767506,2562385147830997679825421976083608812643639566236972311952508058100763140497409139805598119525442573166561435237222560467,312791155741088583963097479009535726364776011445086054243861981338405565081063152158120519689154897866436572652614356,20991059131031532993053694569921676696835153669448128385631771385811995868017514872089204945036177751237554545999566226961109,69453588600573953107504436218828457864220846973842055764856450544376909098186438437960843817363026647,8000292136371185334322398441445111840874405723568161400443148955998965149730903568858699779042289277879825114,2562385147830997679816124825429892174906634969415054734574193655185296598597109092614467792166481127502444605391331504936,38182514128553313291812777961328901359907691609183734662804293129080002308489122048562843947113147412929329607492,171958756401421400545194657341838127572360585323791257312308522267753700759428010049352155323591257496970231944695938794957943621,568963797815901823854794381015299051786243949687478836884894211234203879171130610411840669025548751713094,69453588600573953107526668299962022573742172602963723843164278381432712086482014294090363138253894471,2562385147830997679816124825429892174906634969415054734574191847379996808329398354247641616127173823207800806944637301577,4660951431707867741040359916562395068888324156125352225553243150660456029615523046229357843934348007566324554,315254232085284388378922991936351578978735118277473937314152073770936016671034919870345730863733909977922880715993932,4697654129345482414646789007849942884561106895489836436989740682670187573473924888134359069440809784215450445,312791155741119944218111438770005720994688726004142574201651021263713732875789219217230790376209475154314287477011278,4697654129345482414643805068431484164708174602000955511949137945765403487169282104273000112458734583962252111,312791155741119943670998372167153271415939689646925190430331427191014700387374698194791385953186151521602890109137744,38182514128554680690650763349903204015787826234838940732276209772948325172510420953175172010302885957590063362897,568963797815958862357076375106575226602754580531411696367623861344119786959869837641341522209646202434386,38182514128554680490401978732378592194136595314909663172860895767844703203695649579881191856172175151850030478163,315254232085284388378622598387572496372719784116561785251387206355248150776590112965527344681289529775822547605107540,315254232085284388378856221969626285197168163850452377273628745886859050995480071243421864746133697618715956123644757,568963797815901823854794381015299051786243952097983991967826610523289604304255599649241584708448201847638,529502640778179365267534085809617995444447366837388861742863937603196123183619440193789094698488795000688433889915774,38182514128550852534553723161380311215303517662836289492549924509540877135390192486595225888589923063983524393855,453161253772665061793743376349402930204294950534795986739224475268689568243419546048480711449232948373845772249183131,568963797815901823856312091087350402622899779302184711030708591577213363172108621498536865625082622489598,38182514128553313291812777962725283559947443784475493168663825544702183235683829460367252958011874451603769635839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 42121398950864939996400223482224316895990767173985571593547875536332108010914266244088790556355874081792075964814459768520256225328262566329834823091913007934331279484695952042215020038826042460114804616019882242358852510227737864731325469992836174751084872868604073158225037707309094958240107543787608648284953727413974434117123839080167091464373980579452848815864444695509591075305083198535436211133360276674969107717386140130143362914812670701881451643793000762914066103783952645573359649686003517590487456496037531506208557958352553233229248413979263649817577986550531713593073267386822667478063352444772722461566854773379965395885043477642531822062894657191366554959291793596443208458180017820562373230946260502766224366515091783212410659881452372663169061951659567982172873683337763405434632444591722569726324265985379408027198019736445954186519300852943695433620486526647996140825135064125234929901569032302874618147077471843874506924478783384054412628834064319868717191918807611596031809092633716121572645079319396544173846263544942249928706848033183448313832184557137626978355496779565475359111754476617628318366498737213173679100358354595395948819615765030420231920439866744395714109623264658721362610999682146839949144832211115068539574051373061268273973586968061587695284426286579332262821628370897687753558502189235893553597632457387463493305874365069304410371889637419511521398232363874799626733935174723163867416736478935580320988763641615343682393371232577896834215422733254215000177233152166028752480177651542075638151118957969758899168199676648496443923774232931888930828669461574427816703093327035439085696039272466087773997322823764864320269719776042837411036350731943507008741120256631348430833787517882396226231859657902367587141561206184415627665902730294508127845893681414725867128816822127857382538297234073860997987569317782506589549724389146347602099894847218547690476233247843467254080230530725101445986702701624553223114489350624909809901251756889106932273464717829066247181193266296026664567277122598320623524623563356673634812797252324260634855726579532525235797507053571984595142000601388727556790022236221527358183747978991615535293304213903088936181156313584639440034870408077604562024919150740533872596312830094414909929177486809601875333523831596477792729417568134061172329480553212081421137058046733718583373137080116582956421118358731708267360832046320748984292183888343702220082656358131614971999947216577231051955897867812692261308654859908104367982503888754927344674197434913652291971046713914488285945903803448448228917014739407241533760861084254704186737879020445476337582819107978701009540723426055847734988655866016601881903720598067103631036328574325062206647910187627540968587121782990974371514461202764240197757187393019401912372796075599566155567121385212294867162987285437191341236714899657314229350350597821610463954401872159514658338519837276389205109147634437891681600224878993408407856444367869101832)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [46276480200465233199556135459933215750306874534685907890698945166490141623827788806568524336048044883310305246088796609557567,568963797815901823857101300324817105057960810701831765586532069355578294852617170289993295490947238442048,568963797815901823854672875275782434313738153352203663619440690848439406773821772005588449042689844950083,568963797815901823855097923029709321953575115610420011714057087302805775971326214563933658154245873054862,271179956122053065590004773881314555025,568963797815958862357076167596295142371511582761274311627081495313563432067021309983196516011776296465744,5406898473400205948176042695681285346762453661325226653662847104155445828663911973066489414766430803389632593476653790546,24957425206979715608114619276869399258235692861511871770987569968033708823259714925788076565130720972716836379548754685048155,65538393181152750258769103946965552261778460232613396797966322449260213936280023580310845887181807714612214347100,65538393181152750258769103946904843858896406199147163613378087483427638722559644220271726749377466955699551581533,4398207114772507318418181807370457889012666728261778942122875894865247049932897106034688322094316693083708548149806216542,8000292136371185334322397955688955031932732413790298533975505143852558700974006812365108322770549047658919263,312791155741088583961929299979234884632157589039923673654076373923986401195925278166826640939172203435719457352299872,36030112684216379952481745366112318737527836150462388747299254599412142991580268709644644024504784718057302046970746037712225,4398207114772507316178437065208952950205341032612443832793676255870858854134824369984931671063019680984819996953925498210,2562385147830997679816124825429892174906634969415054734574190842994628401857606795907332608866220344783065928783922050404,285799435537611493009426565084386637157,30411136949499266549467920294332897724281522051326351141828418776479062233993141882803834916657459733484191007622560332494182,19807763923187728292281343229233324659314060809847230090296074302496776994720091802681193735397361417494077946071531445442253264215192935,568963797815901823857344133936345321191825743440184705449862370210459812292773646841210658526597889504616,568963797815901823856858466713288888924095877963478825723201768500696777412460693738775932455296587380074,4660951431707867741038370077241129983833401431032295744689663021834382305391015649268894979764080025264043372,568963797815901823854672875275782434313748027183114701679635744410658383668814022494392494795259249800557,568963797815901823854672875279401158066140334872797738723087480224293278861823545257091860363215670195566,4660466868015708958616642645365018671894172441181500177359749797299911766526936570592854233932769841688137312550011385199,4660951431707867741032402198404212544127536844056944399763540480424103218506863206502772879037985806906144112,4660951431708268250834297257849795176009514657678522963752265624281684976208862468818952114521434200935085425,4660951431708335049319526462918058217535035009459034492133615501493996223791493736108333719092359789489010034,4660951431708068018347460727791149215933295707081710558914542757544583531541001819030688133985481781602792819,4660951431708068010199316822453204870859512953444197914708669182880838528996440021613162934932134956869203316,36672854840491326939714692990678389,38182514128550852534415199741028656763013791318514713035332482525296480416005296878308990736961528753176172410231,15118082161171051887266389171338057857298493467007919337334095073208270140955908420984,20991059131031532993154492106763617826653987295239933486980615333951207903939433696514003026912638806955209122200293046596985,38182514128553039885472180086963237831753702483399622237543783483138532579002580536711782689673560619408594941306,568963797815901823857101470781628633348021272929253947546943922339739556740485181143195026864032165508476,4660951431707867741029416680478345138360328848590869347470585207174638262670647030023519502207711490995238269,4660951431707934502859934251399003661543724867759098256605769469435809342956346887315376250152883454983910782,4599945386498047025108113586679923411278739341545896438233706934082276266996962923969943984659054198043230728755456619904,312791155741099783507561549563484696988793092961751658681955049842482988152148867679552364814157185344696705567798659,45367528243378641100755009880775064342302792563473474158889350744246589092840356686366517064145371261344150394062572001277316,379790538807727563149542761180239864540273575477155770503067032630455144301822872445147291157663861623325635623193776865465709958,1408686132440504635979515982174862157648217436174895825813543075468410555691287254877224000588740776353143753573575342270317995341193,4660951431708335045245454510256496738709331869147386713071234740264733001537813833498096404942192817419171214,568963797815958862357076167596295142371511582761274311627081495313563432067021334161712908304359790589327,3550906373525240419519375391683422806699230496808959248926521533248774007671674918150068499459056154164146340668459038096,38483182627598191940757977048638308690252891997113556327503903747647937789898971817126933956876354115495576843665,45369565803617308150100296127335592519201801405088975921594575804948302755135385282831327516139100709490886249444336438719937,568963797815901823855219339835473430020507581979596481645722237730246534691404477018058731964654692709861,4660951431707867741021956831932198338727998111576854377641756572066009889017351406302397747156651930571355638,4660951431707867741021956831932198338727998111576854377641756571486179612191985406419384781017333873036604924,15578148459308954308956952320292349,20991059131031532993096253001099399088094558128265278588108726730445449449571033205358466346775583479267396613296155613312511]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6516194063157550281196496647574014288787088298581024673055397940215749451651152151520904436772469363745626059632208393619294468724034156199645845520510914329771920949947495640119010213554730783195242104497552617165590094606308352252799789552728852811264905777621591030144940075447155495433876912786488563311257283399139924889975603922257739515003039390987036181695667124399992049404778357492007258839566575538091328077889931047275641551864111803055184026699005475135579852915562868083063255884256190108126971012661771663481852239593341307145355398621487496919802265334099592286170353261835453212192585403108902212378254811760968092069102519275542094627924262175611235081222803857620804284986366227199865733897233859641179079566446538820572066294316477279236920300967785236587689281304675050185053895547337879192937306385970104727215704726743796281129661206128481590450828056653261397217553980144898369186559111769156560810970645117764965374707872371342356617729323134547067235459344129515814578652508891873285061288438297795525611573692454072561909760119235366562559868425644238532743873631996849899452595606172517926515405541990215708306294758256616368130616155068356277096134502258002665827585771395815688594469774842629732915826548826023548698394189626311751877250553987775709588321028975925061451366979744652358511774547356667669678320841669266833930641050642335784875786822410848611407431819978858574934257035795940088985122058144669744627173444419931357465458983028313399223050810988658876387652123211820228044433321933387878010223333397552162699737389811044297982154043750343261824123131506565060117929724040836074332822299341627957423707727226341244499981813235449463720080031992692088828773109635267302392210865526387756451871125080884771891104441948601763064268857147598594796614459464632275336927730324217642779255545297419181976197848546658431549755246366254791292734028190661768668160250775530744771959637654860359978368599388894708567217412049393816235321191642012653800985529080453930896826240391186947910444879228965140293556075692129942961642007422145495559751286557512720608088350007228981725792408568309368868534690391235754426139594705029388823980862276538325509078640068051995113932447759506911345135429836250049619792880308388116547793863705375448833848074076006559743497304713414511181133006546172994133982067051686539024876124194348152503445649289917525102278335326979843407721717862566851264818387284579328572630463960357806177925859560458765687759648075093213846236320651477037558567154629752007529836022349414239218797313429388301361966904864397003810581994251345918718939094471638371063398452089961539094651153138954167075628335619654766661398259695150747057543826124502996370364421668681772071583341030426390068932244434606125533331859271218315056826250179923502458214334549332659391910137596560437871528888007808573762286274155473933285518213827691836678497898749274599328612107435707944149821165587337257763325081105986175064850110709155687690835136726195513702523448972424626778940821297224882921075115823647582)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69453588600573953107326579569759940188050241940868711138393827847930485191821831588924689250236085800,69453588600573953107259872470188285438687534121254535091977373592929011269191541308284020958641108857,568963797815901823854672875275782434313728279521317151473479224303551285683137785427021514997968406689728,69453588600573953107274704713781622532500482139584818955675562894800278219132154591289144168157394881,249132000256373939755856263975882045879875629183657532297243762390812916905529756238121627500959648634927319706992440655132866499,238297292897638558528013024887391995974904824124239678219063406153779151230623285442134394129438192257197332924507189417074604031]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34958376127009901482850379810870810022656452294705763197571396156473120342779507003016099141428427021531785389697317048261330836852098374653162915408650033753224100356722391761510062888275442142579016943457261330694759397566544766958358264704028496298207975864826253015555042511046500961228118475903969882469020752887976845185184959936327319662415477555483051551066214946398084071223551492919541886318555369848860041552830153692792317446611535030884005478223111937349906506652600879177419303497617386062642550249662081841513946935590039030802033534239079568523650541799552864065769990171187216622939994700341203282136232448804562787676543310887594731404951114040826671255648977823190812601673289327632249397792021118340469331726482498598877393225616166281905067643703803760973085182842391591511918073505022953829092626963528310509159821508673773016151701491787777559557372015099891939037530754212463151544351903550307857714225011472144913812689536881322922177174233661715476940716595485226339684838788231048175946049991567644743163568763566961506483342041630589398346391087921954310170717667789645997663512748108493382019434671004029826918044393525213202032210151224481892237310926587537658251335684795285399312226535569793599566677274812429596484494822788838479652613154206721186857448111245008558524290222792136226224176721334901354388134052100761641525435622389728020745482997968714825659014396970105169093589140447568141061039689262659788471559515507050473728052237115607712426071851138141325666708750442426508748161408915248228790300954783749514681229786771224815564165125126183842579220536415713660463459405672085379393392812952776037320126123584529841728578812483450876942522191520309208555375144551309176184003766594558558860127985647249127281140169537583144908103644490589715460011075105369323644403106423233797958992270522314040540847837541424485391868541079520396182684667597043843812614898051106350940959430999041372267444197723215524727249737417558393761290314140028702668745931735017327484628924537902767216565376206461152890805253912380673234733023675785763720632390846456169256960956507413244832948520852370565452329479852502478980924863195926910487777115007367467044654308548323712339614133112605550905428310526360844350561816451999125193607889428806642381588900962597670412781034712114551013887665192794156841042204451550423153721306649033528763590078101648626458643025148169614900841815420384455063413481396630818351538041313158092669630541267661321808315765353467913286254077980317016389424239079080611690483702399362742683003956127356475581718383634504816157597734319751297456456664670389099190432406572719658586674503778944383381090080930521517453213731970367381172248250586213254727917217447884380560198121445937375658965811366459116437432165524377810999018910195686718587437261667332021394596070352354620335982304)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221264718500135163558651146030937339786880035953990719894237418092195942100927097995557713988]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 69 s20 14336 (Replay.Compact.unpack 69 14336 64099823930438025078153741938279000186162022626465250334537090363224193765322524319094660823885448288073756401911799856143990671387295815792349637298091203713682484765983752790291854088692338607216583965784870470537606431487654881113299954106739506731178627884983556035044563080105098197242085058662735417516606393711341404584176737580677428987231360899549240875193523982)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757981678534948555309042143040972151689752677085085704 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14404
  rw [show get s21 14404 = 33471151037801232743981757981678534948555309042143040972151689752677085085704 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757981678534948555309042143040972151689752677085085704)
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
    (b72 : f 72 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757981678534948555309042143040972151689752677085085704 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757981678534948555309042143040972151689752677085085704 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j13.mpr trivial)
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
