import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 44535120011273) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 683387635040142859982382211090) (leaf 4243733))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 84114854322185)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4276505)) (.fork (leaf 4342041) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454287) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749209)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 61026184060943) (leaf 34637770711055)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 98414008655923) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 66524279136281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 34638710399003)) (.fork (leaf 35738222026797) (.fork (leaf 35738221912093) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 69823216705583) (leaf 34638307647519)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823))) (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814693861076803650) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 4211015) (leaf 4342087)) (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (leaf 62127843434513) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327672045651)) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4342109) (leaf 4391261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 64328209031237) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 67627280851043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4243821)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (.fork (leaf 70927023743087) (leaf 4260207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 921101138278638931019851006004)) (.fork (leaf 4325749) (leaf 4358517))) (.fork (.fork (leaf 4391285) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393785)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 4391295) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023611969) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4571527)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 119310501748873) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (.fork (leaf 4489615) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 101716973527189) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 84122639867929) (leaf 119307280490521))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4473241) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 1020129090227928585098253926428))))) (.fork (.fork (.fork (leaf 4489629) (leaf 1025081454921766890906921844766)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 102816619602099)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 105015642841239) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 4555191) (leaf 106115288719541)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 136901614280857) (leaf 138001260044443))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111747289221) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 118211393151111))) (.fork (.fork (leaf 114912858284231) (leaf 128107668906181)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 121509793849485) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 132505178579145) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903761928345)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 122610245099727))) (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404873) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 141303419363561) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028021) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 135805995245751) (leaf 136905641107641)) (.fork (leaf 4497955) (.fork (leaf 139105067229307) (leaf 139105067163771)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (leaf 141304224768221))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224686273)) (.fork (leaf 1267728283084202655529647472768) (leaf 4489729))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 100615582048281) (.fork (leaf 98418035154991) (leaf 138000454344751)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13690830883) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 138551887888456)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138552827412566))) (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842187) (.fork (leaf 4071435) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 41 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3350675) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (leaf 4071571))) (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3350563) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4071459)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 31475548214)) (.fork (leaf 33354596406) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20872429632)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 41 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25704267840) (leaf 27449098304))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2744387))))) (.fork (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3088451) (leaf 3350595)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3842115) (.fork (leaf 3842243) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33354743880)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 41 1 (by decide)),⟨(endpointC h 32 1 41 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 27449196620) (.fork (leaf 29328244812) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 33354776652) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 27449213006) (leaf 30133567566)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 24764907604) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 25301794902)) (.fork (leaf 30133633110) (leaf 30938939478))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19127992432) (.fork (leaf 19933298800) (leaf 20335951984)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 13 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25704661104) (.fork (leaf 27449491568) (leaf 27852144752))))) (.fork (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 33355071600) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 62 0 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 44535120011273) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 683387635040142859982382211090) (leaf 4243733))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 84114854322185)))))) (.fork (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4276505)) (.fork (leaf 4342041) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454287) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542)))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 61026184060943) (leaf 34637770711055)))))) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 98414008655923) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 66524279136281)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 34638710399003)) (.fork (leaf 35738222026797) (.fork (leaf 35738221912093) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 69823216705583) (leaf 34638307647519)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823))) (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814693861076803650) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 4211015) (leaf 4342087)) (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (leaf 62127843434513) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327672045651)) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4342109) (leaf 4391261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 64328209031237) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4243821)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (.fork (leaf 70927023743087) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 66528306159701)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 921101138278638931019851006004)) (.fork (leaf 4325749) (leaf 4358517))) (.fork (.fork (leaf 4391285) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393785)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 4391295) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023611969) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4571527)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 119310501748873) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (.fork (leaf 4489615) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 101716973527189) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 84122639867929) (leaf 119307280490521))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4473241) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 1020129090227928585098253926428))))) (.fork (.fork (.fork (leaf 4489629) (leaf 1025081454921766890906921844766)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 102816619602099))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 105015642841239) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 4555191) (leaf 106115288719541)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 136901614280857) (leaf 138001260044443))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111747289221) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 118211393151111))) (.fork (.fork (leaf 114912858284231) (leaf 128107668906181)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 121509793849485) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 132505178579145) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4587989))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903761928345)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 122610245099727))) (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404873) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 141303419363561) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028021) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 135805995245751) (leaf 136905641107641)) (.fork (leaf 4497955) (.fork (leaf 139105067229307) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (leaf 141304224768221))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224686273)) (.fork (leaf 1267728283084202655529647472768) (leaf 4489729))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 100615582048281) (.fork (leaf 98418035154991) (leaf 138000454344751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13690830883) (leaf 13825064995)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 138551887888456)))))) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138552827412566))) (.fork (.fork (leaf 138554572243056) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842187) (.fork (leaf 4071435) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3350675) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (leaf 4071571))) (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3350563) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4071459)))))) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 31475548214)) (.fork (leaf 33354596406) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20872429632)))))) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25704267840) (leaf 27449098304))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 33354678336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2744387))))) (.fork (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3088451) (leaf 3350595)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3842115) (.fork (leaf 3842243) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33354743880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 27449196620) (.fork (leaf 29328244812) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 33354776652) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 27449213006) (leaf 30133567566)))))) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 24764907604) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 25301794902)) (.fork (leaf 30133633110) (leaf 30938939478))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19127992432) (.fork (leaf 19933298800) (leaf 20335951984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25704661104) (.fork (leaf 27449491568) (leaf 27852144752))))) (.fork (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 33355071600) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584645172782617628673,43650142401897039155247632450916354,43893531317140859200334999466348547,244597423605448176702958263867608043538,15659842670925289361162544214577172,20771693305280312827445610525757464,289787362923792259055307651535326547993,1911588589766211018007340781599,305741587804228498985678562294759821345,42512821916204311943080085215842342,180786690887057399296261342489443831848,180786690887057399296261375476134842410,4536095224758256227553485590571,32886730854116157514563312765433374896712696565807,36348583891762914624401709066096690,249914984625695158228618696732784169017,233962301564917945434038904101108486205,43567269502090665129625028923592768,196739373710084838569004015051107209285,244597423595527730689204753130610757703,180786691055417244786286724495748370505,233962301555033768375663631139632320587,142012026956,3169205089899514502266808701005,140940972111,145237708880,110339657810,3644650234838908657026756776019,35421207669742643482709,3644650234838908665822849798230,41216362200273177183272971102195801,337644682622678749505226878858565652571,271179793743935201530920368754601496668,233962301564954217193286210091148644445,42269670743487100654289191162679391,149531234400,129667010657,146314006626,129667797092,146312695909,159520016827088088620920342422063812710,3644632100508856551023087980649,30506011840789780518678424959225964,3723878398533872701730916634735,26854801702185222375792807223038065,233962301564917945434128989302559871090,303083537579696611855188474320744878195,249914984615784383621548223609961156768,249914984615784381850534671952799076515,212692057929625910616795628322530791620,6154882267793533346930356730734165266135311712500276596935,2206991148294064896001969964121238533673771585601999573192,162180745131974368052331511499049046224,3169281252668872079474821173458,196739374274607258476056057037340283093,206045106109543777467506054760994902230,25962752021863400093065534578921689,212692057335377215059369014069516308699,1644360053834124851057981014944967000494308,35537218124943994551041024373493991,196739374185455023761037313553412002025,27304442171710372516183,20528264717921630841987060077302125,14929606600550300934881348075032949,28051717024492815001353241947745044713973388451222543942648790218084749733,24015571433298488652639064568369609,229799665325446207148072962142587104556477384719672191528695731527377217950189,117650714728293120905257846405787455983,8478196807850910276250679237589645260366217355025244405936250929378836245283093208997250864812543]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8757062986870863228988755533060537648969454970424174797265869746820278496348073462458470160299776169483058381136341873686228751679948928705079327351308834121994653531141913421509660417850677856833062286836243097985982482495825268332331967493648079400772453298506058630403621074330380090126860928880768407198814773032562430139135066585040566655641098410233600938944307681047148495101525777227267880432564753518468672734302673731391949969344789285112926742887797191760636871908670915168916162851353924149264843050760753373286188394851664788865247117813875762146800645551297392002939829417108554640629372464007760038642732168336965954822121414420693037651470983496946564983412455430156777461006795057689586276502753102220920176006713382595709135109397920364432692327927562067610221162061623497305761388635014957633763377147310344062985777009866874153990562150060545254766707083468582988408038729569589502907800339577283463309520083228746981872425455238708563723105239059816249915027847173695470936522507150395985321530307337180103328386058890386437386020818364872908535616902298107452949666869482000604155055425112772328013436143496728828015297137855106039621807229534590538367236215075851706287215282652976191592270350621242200686040923687258372534683375341053220016389313261569779443910355863181415791257713443511312959420898841276491875181881803621501713485228300977953244107593651299536050948675211563304446702884459470302125398839866094271731960491719051894341130208861792839231975940214044955248438142150908147029183984164587365730524460265787935748243175832098930131180494328219604852424993146375613264519083155068491115091690494216240476622337470123724609532086942772698722818285026221333519050926955521270241813529650638764446381673531063722632202670484179299330780084261526764061201265908094287095751990873964766559066344688502924121527638465398479352657614308434225552200174423050469636509736802566601525721001576902679373366295784635818085400286170134464723594388097669235223868457168283864659079166083926558669652240163412431827411351614143878653722552223362425208738464360246242632717015458245185829650395310562534769867894868241162941844852623750262145458089897174561428445807995885701791338820645733935053638501692608431984003348386916935037417584130200697053013272026121357762457078013637742225177334703810482786254327321054640980879377416387380119327396880142249270223919089178848714946107641462556112592657334347936057940829806192555268033565557168897935419749052072097423683180728996540348128666087804032783760132895949824766600157542645520164275709209015966860669352003793203061100000878160112424576722378579459033460582185920988381057588482248442802363782255073771590240183306129018593510482796542651833492898014315009114931746732363129375863795940993892896160281125679514195314040778130827844782938937560619288794357556501121610157368662780642184903639434417057687553534239744844671145105365333092506249549948016018713204753571774123897929016065064279724945712131673872643660606207777545179550127641012918272070721348009948360408245502209037956676623037094663625673419647968815769780653673352416358309582)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264591,751328401830199965595201289394025873053751355124290135,206045106198743160141951853787515392600,43242750948432238402841872903017050,253903155380969617994779996593158066780,271179793743935201531046476141237637807,3723878398533908730527130325686,212690516010896621932307325074059301561,2911758290802637286683556647614,4575694797429831507103958143681,4660931269904193172526893702100789064052510656179345400838622567963781854367201783412814208034467515103482565,4437082994599965164110731023046,2221506200552036980309000792616955120718535,568956414809952497392516244682308546057879076765104155205006104889823777707598141157149714530517247365833,25962603507745050016945417319125707,289791500822561956476607493682885169868,311059879228909325849004238567654429389,311059148824479106845913790120268010190,7405832655303098032860190200639126858159774909499028280016,41657524977320113908159717963498964063937754141396,42594189297145527381072347183256278,2504646385162247045344412018594736892187353,4912455596463820795857493037786,2269384411338785662588367071689557802183761628610878915221204646928303494955191806012993082077,44542568424457712653901311507501791,200727545010123037155373195676716569312,41945152189828673927506035142103777,372204367044940739490769006057225261796,20991079307323585645392306662921238988897086422650907227354874166908457405062062399595988090767191863760113985007577045963495,180789044280418483373714350468254405355,3268289863133308068728265839340,40242687689799242288995239051301615,218009618434841479800169116966624727794,2236791835717433885208071940675007751606938134312223935211026399738633394158978418714058724084,233962301564954213651421278145123488502,2373977959347879584934389398718513078211321,200727545178486508832921899181491557115,253903155380969617994779963607809233660,24502874146735860711267074377716477,1723458769681143391468423627195844455021968099108408000050719006501329306618617568755842585344,2945652335288189245015661643115705683481347,110356576607101797108096338200095887757124739273478,1481004570367263352856031381048371540398856,1481004574261802910617315697132754115498761,30506011848043777960030392468935435,180786690877146625427060612515202601740,253903155380969617994779963608614540045,25962752096817538833002882751959824,42837340469862738669863241236419350,43486615319706200879726026239841049,2232717763764942781445952337501257953794319555552516265695377391943861136063872033303181169437,45434994447018386152554990564086560,138791064353,138792375074,138790015779,138790277924,138790802213,138791850790,138792112935,138793685800,41944676733798531495709248820712233,41944914447302065171209562179834666,139863954220,139865527085,139866313518,42269195287456958222492404841288495,42270878994727583840171703493071664,145239020337,145237971763,145238627124,145238758197,145238889270,2204199260096082107827776809660457701030114640013568955200848152548963293362765031415124366135,2204199260096259976238194097863526659539598998041193158186471425652899797867185319416613606200,146312434490,140937761596,140937827133,140938351422,140939399999,42593713841115384949275560861864768,142011306818,142012093251,142013141828,142014452549,42918232394773811676058716882441030,42918707850803954107855503203832647,143087670088,143085310793,143086883658,143085048651,143084983118,143086752591,143086818128,143087539025,43242988661935772078342186262139730,144159773523,144158790484,144159576918,144160363351,147384472408,147385389913,147386438490,147386045275,147386569564,147387487069,147387093856,148461097825,148459787106,148459918180,44867007691916920606535985130705766,2269384411338963530998784359892626760693245986638503118206827920032239999459612094014482322279,150607008616,150605697897,2285680699149461551278514637196832827472173375760206405226293770523138545353298499662460261227,42269848960903835281478738002482028,42594367514562262008261894023058285,42918886068220688735045050043634542,43243404621879115461828206064210799,43567923175537542188611362084787056,127616597381139409817474135336864093041,43243424431337890851080237217977202,43487764142570948211683791339721587,44542112777886345611356556604085108,44136484395272087592125245222490997,43893095480028267547037878207058806,44542132587345121000604190248211319,44866651141003547727387346268787576,45515688248320401180953658309940089,44461220852975272587126889360790394,159525372155780258743670604733745140603,44217990394058842542234905365320572,44867027501375695995801217406473085,25963197756440607443559670334100350,40242836246231619887554211526120319,37159692081219635016118158491751296,15553690539941110135185793178227434509339118685013789124143402121866301860575847253562227167892353,15553690539941110135185792957371551412041077487101601531278587643430814751123477488361452006314882,3169281252668908119266956415875,3169281252668872081673844429700,4437086614293784211702045217669,4437010451524426632295009489798,4437086614293820249297304687495,3723878398533908730527935632264,3723878398533872701730916668297,3723878398533908756916214698890,5070913132336810622118589895563,4952064843050818288247934423948,3723869935610413541557664486285,3723878398533908756920510714766,3644650234838872628229737812879,2674044787859293618926168249232,3624823851102008771389601289105,216680227991626147812073671582868935570,4516285764802221305012859179923,4516285765982939033117443494804,4516285765982939033116906623893,4912455596463784758257938600854,29856974740725743914825768683082647,3941811461496542637806823084952,3307908778618033211142551573401,3307908780684086572792720855962,4674761435005335321266385851291,2753282622960706511864854680476,3723878398533908756920509666205,2931567749578026538715247285150,2931509719957967308410813944735,3248480404358026903089242706848,3248480404358026903088705835937,2753243933792595895187973280674,216680227991626146631373964474400740259,3446574989898129970780940669860,4516285765982812925730270483365,4516285765982939033117445460902,4575694797429831507103957062567,4575714142308998702820923478952,4516266421989107470946063881129,215350837716757361802056456785755214762,215350837716757361802056450171237143467,4912455596463820795851050587052,4912437462133768681051288769453,280485769175762097949789580204547707822,4833217761362263787724288037807,3684259480983130226464554357680,2753282622960706514065220506545,2733473164185317266431576445874,4437086614293820240499064181683,4437086614293820249297305211828,4437086614293820249295157203893,3149396840492666722633322009526,3169281252668908119269104423863,3644650234838908665829293298616,3644650234838908665829292250041,3307908780684086572791647114170,3307908780684086572792722691003,2931567749577900431328611144636,2931567749578026538715785073597,2931567749578026538715784156094,2931567748397308810611199841215,3248480404358026903089244672960,3248480403177309174984658392001,3248480404357900795702069695426,28559851264043388645279596993844163,24014927634359034497631122274653124,3723878398533854687332139701189,28559851265248772635984480359683014,25962603507745050016945417319617479,3644649025913053013600563106760,24015492156778941549673108507726793,24015571433298488598595869039924170,3169272794910591342927906902987,29856964829951874714095794441851852,2931530272877618485211369182157,24015403004544226530929624579445710,29858083935000943687647064321692623,36997502145959059064354061806736336,30506001937269170889557269914817489,30506001937267399876005612752737234,568959149073705048450157303302920411395076129098158043529973436626157751501930142312907733112236142007252,30506011848043777960030392737829845,4549711394572603867728902718383357571207631831,380174945595684516549026326257481155495175885068276698,26611551472501989533895802172478427,26611551472501989515868194491077596,35374939035030261663501614721930206,354244615838900883189965544579389297632,2896650335649181557428597256690425469670369,30506011848043778176203183173145570,36997412994932974555177245632369635,2896563935180329289225474785376220488995812,28559851377683448706738262461387749,134471353372573996202513605735724408152606538601447,36997254537398282319101285043016680,305741587804228498985678562294759822313,24015403025096113002293316307948523,36347989618887365047954577283879917,108163253709872121097190598311940256327146248868848,36347989610424589072672802137445361,7239232804119049745371730425634590856876680098575943128531986326590458,674823992666055700591470495365149621854280193377214605059617109497868357287740772923249246485741248464378030761481213,354247131342993247830427383323773178879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 430559854287688503232395964571558572153361463307413431928718119804836070230323261894538648146166059298609396504211838110397330221619664409054130784101267072530760596349942415920565935634356398159759266075713100753874579142529100458044877335810194405398773357033898034423111631510886380240017748776471193590034945820973473643146579426289907395015187350740366523918305916491740665268832933160471746646681186699666147136615856115860361229513651796814659573345018820287969310978151216977652202424239552584480134018402215082596810262806143555909518884255053749924073888362067069233214310946391724417913782993245149454743995945864182539915925848867231923124906136417838823580458843375111212332827040644723069637216965258749487545375565330093772045975252914084276413525561240323520477121201195997948153343115068741589560019016951996591029243523628696085178111402871646710019535403131635403541197056955869284733757016043250019102376870373563687608296963106437562741800558281894437315076736007498858325217549508013285894131343042982498362957738041536125496557820111183418763483734323220546181922767912837247037578672996007935032402889309845448323739380783666964525699373543672134786538281087192574515734368976231019172128405826184518402430740223511934259351911183885659488629821645951240577260161667968050259096598348321671573449239313117318836243936929929899517447528969992591554849636297397524084821005945279315316710823442082716030648537902012157102605402524924378592445220991495912017281338529749807225436631325032596886336726076842471055682934951813897289340427270033104822337163850305797046306582363320803399984361265549815087741559656370644975435844293670836439164585663334223599760857983945126434622283339615308586863807633439102173190048521691290500548482137687000376931967687103299090796975437070502753358979992729582329189214260852038627529014543557651832030941594249222323949081071678583832643036066010220356042103265630671320091767609955534351170833557321728978405333351555887761674521474168767243810835309725114442529421206908844350982500140578290314282969256549749274493142848673908500763751178450641183639423695501340458203457699934085868636534233327275543592992063500371487098263114327891409373535423030269548486547486192269567111164788490081468251693601531873185753270078290185591111919427933201074667791038715585868756210265168687266375868371364886973352612320703928827416540912845899980456741511131374831934555963975899290431717075710668525045132200552244752207230962809862118145168416757307009964095043390804139762177870167940451366794884670759901958995693605461671269449021897379806988777622959665515390262391353960663419722596998693083650502917084296594684118357362001000438757133480401662872956344640480228479798313861793361527424999162762604066255530615889936879252986833710408963374649136516593000776582809160663813220013635061582576052633650669755059350451231682080249393855088253601407393377713792980468575654403595588423180329982508125821056221029663298579548873690959271692305872171790583992974614433909052209387100581964006603800174172215137219502862751613021863888916789618085585374950891009444099062206808610284151826031096566714863711079909369050796011158518063751814111114730080294610167930632974914828601678026212563698390606655665299035266447397429948400712030030692607896886891547217472923737006108545102512143624014454770570367777592568778228738876229403469980739365017811621529350206480900638987700616719582898945180133738050601832760033177168444763366094745928858032762336049257747423145630458877090501922790283048205685784971933697297928641612043812920557462028765106084358651029407360704293790628282199226397038785669856392195387119187390067185663315374999446311182153461293567928930833865298795112424699778344226102100673218505847867819094100491765556024212064312706447286686790997940708319145889978707651779703992906578259308174353206563190562362228424575864537372315874531236837326523869585740505351352248287465636543785992709)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1481023850745307100354381416260042961982464,29856974723800339718400574065513474,36997412993724048735567014506140676,305740289611161948329642283204863235078,36997244631460116396829827500610567,305740289611161949215212099532488086537,5531221893601067047596593882825090231511880715,3479275619725248328983523385117586881175983117,212690516020761455292052988652118086672,353584951541336113086410922290035364882,26611719851690145441419647567270931,149835152877050173689055515027268662193103448278074132758942857057665585594087468436187306084488746004,36348613544293942338457013966607382,233962301564954217193286221088143971356,4516285765982921018718397142050,233962301564917944991317059540984763428,37159860451945310204367207345001510,212690516010896621932289288684243522599,233962301564937288689946671139265156136,233962301564917945138891016524679582762,4728248039213607473803321072649480717419746347,305742966938750860027394045231904461870,1481023850745019875295676635358312045745199,180786690887019922300633359198328099889,1644360053834124851057981014944960557257780,269408099156990343750078204944663368059641247310124085,353595011675925481313622101479824364598,305741587804222453913786439643521487928,341258444614200906683808091031364788934652587824747578,2931567749430452586125570872380,24015571422418008684149211246236733,3724022261739514582722989003838,4437086614293784211702042039359,212690516020829156466243086382749717568,233962301564917944548577176378059789377,30506011840789780518643240049316930,2901980534962489597410538748409165874566211,4516285765835455165716335203397,212690516020836418285482280756957942856,2853011777545171869053897302618575758234697,108163253709872121097190618865302575331717933470796,180786690877146625427060645501893612621,3248480403915305045320213468239,233962301564917945138945061925136897104,116932263533857540553692416912386727294233739727957,200727545010089187232423986059018802262,341258444614200919313745958197302217302307576102360152,110356576607101798487468609130603525259917163533401,3114393154319847559569623827010099400595163079416817488987,3723877189607836898926196954204,3248480404358008888690196354142,5476929649892202222477537252447,196739779833637423912041247776539153505,397739251164516792961963108,2814859607507293618933214021940750292456549,446096283949101959950210152,26611551472501694385977413647635562,1030085803425866628615685379181,11683460271360928952060639893886064,24015403025094932410672598896252018,52093929536524157817976,568959149173853891158727006070551543879149038300594586743371985145277875328638911393367793920137857897594,19148843016445345784024781799429245,43243127347496064133614159702168705,354245183993966258135752028319805183107,289791500535351403848500148974770361477,196739779833637423912077283177338770566,29856974723800044570495402229896327,218001829662727834747198721987784578184,26449272401930184010181749831210121,28559851264039846780347651235779723,7405832655303098032851550218666524904986062293192180733069,233962301555014424824607943530302182544,233962301555014424824607943539160552593,289791500574969112473386983034631885971,446104400660633770826765460,289791500535351403996074101564446774422,79197344919,7258713083013303670230472422430194903333420135508447859866,22068687926168621525962682699879579,26611551483382321910427464744834204,34238985495088146722386423364818077,2765985240045132897769147393483157471630494,3836087548218650282393803440915119821295817888,285803329829580036330057194135986017442,2285680699149513445132847329674780630072114720866436289780651826558263110553494820389256729764,271179793743946081863423007803809993893,200727545634048443732645679314963469479,29856964829951874155576872342688937,36348613544293647100473241506714794,36997502145959059028320866741261483,40242687689799242252957645939315885,19914371984280752450276400072592597764486571597561891083544396689228626163215282312371,1644360053834293268931615558167771929416885,354244615769565360657607717522465985719,3723877189608053087101741962425,24016086405474498940258565040116923,372203474579310141894088338353777874109,24015403015424706445376282910921918,271180037271499730046202059479529034945,212690516020836410021160769758677701827,24015571422416532836517127920325830,353584464743682867896637870471059150023,27098388727737259745465289083917514,289791500624483086086589599843102627020,30506011848043778176200975827375309,24014927625896258540359344638301391,180786690570086717552731123186665788624,25962742186043669632272908510729426,353584951561122601090581810463697343700,1898643864738905045799046991866644459477670591687207218173655718192238127913376546594474202328,35374384433056663080494796507845849,350936555684355638941192705867319153883,22554663466326436531393935880426716,29856974740725743986942745207379165,24015403004542750683297541253534943,24014927634358739277657348667315424,354245183993957794326849152608494523618,180789044280397931634582743388680099044,24502874167286566609022247913329894,212690516020836410021178788556307436775,3723869935315211557992236618986,180786690887050145888953636101090940140,37321971167507476194809173950993646,18290423920762411317496383329721820098374555934349843491715719294419511938187677498197280624776432,11280538133259982205459231384879482356524236259778277807345,212690516010925636152086164764332397810,351586159847331051444157930458828608756,4437010451229206651925134546166,244588337076025294150126596262206149879,353583896776796470836774495817057768697,35374939035030409237454178627523834,312791456391268754681830207451002913724258203874549871234709947294070386364225804541179275169509518785132773308404987,227315350279731086245170045999448265981,30506011840789337598627087415743742,354245183993957793293813470082250151168,36997502145959058920225662143010050,359053624936848659371365649,233962301564917944991317048532981880084,455767690506018993347859735,2703702151933648721566110946584,4912455596463262281318677255449,24015403004542750683273349849847066,26531454578315516820026957413353628468982415862802726337232521629005188090890654618910,3194238789187401439485032191642059630638743870559842381989940169950603680703616290,105262288946663110514090840460802215974750161441340379671893283,167502038204720104756529083238304879909,162184233775764140360870569237741704487,29856964820279139865504664390112552,29856964820280025435358374872519977,253903155390880393044806541069214749994,233962301564954213651295159763369727275,29856964829951874587979611712689453,271180037271499730046202059476307809582,717515520338587668906927355420782432123262434069992700755181081906,36347989616469513300632327317919029,29857420400348812579478538015905095,30506011848043777960030392468411720,22068687851210498055109441380160843,30506001937269170889537466087019852,30506011848043777960050183677711693,26449272401929003310474641363014990,24015403025095965428340726094665040,4912455596463820795849171539282,23853846944154740722340333189535060,271179956122054274515806374113321948541,233962301555033768375663628940072195465,36348613544294975410161736666748299,2901971893276794588750624522022908462208396,289791500822568000662839593871653606799,196739780002075849433127916062397175185,2901971892952276043554826052449351789286802,233962301555043439782094429789128496531,30506011848043778176238367545791892,2901971893439053865579837921443282954589589,253903155390880393487528398838243988887,233962301564954213651349202946281674140,4660904391053242267361806375051255253418975108975218274510860582499492384961891171670333141641726919403148701,233962301564954217193286192484198159774,30506011840789780536695022758958495,249905249059174631115108806890540537249,24015571418791378817263514471896482,5002643187586522081813436831078295751597802841899214083499,9024291662490232695854643721978398610828715440780866491823,1110803949454071909040392488420287625696690,134472424053356799471116692638978624781721787176371,116933333969600480352173641170382078465030152787380,29856974723800044570442618959861173,3169272790188170816862733473210,289792230989302851790598324310127547835,233962301564917944991317063940371912125,40242687687381390667784777257948606,5002583319729264334712234570530887189784285430009872029122,30506011848043777960023795668063683,119857585710319015125355296985217002404918193132996,1595459957349382108992000183049648198050710214917854661,149835152758885672905772232860926144552350323914866372055897286084652753259823924510902928423399232967,3248500955949368384789242484169,5002583319729264345603264397621220516325731590160396096971,1742360707161502850043958919361707052144077,5002586317634810261719083689294085095592941990252101801428,1101598103331327233380693813684216313742236358567826906,5002583319729264334712234570530887190522155192958254093793,2750199264480294642141215366680505602723967235270834437200110136956404,24015571384941455868053897580418550,1312285674574737977108189503454612166317563,32690337647760850573608685639721474725631930895714377709107099479184774655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14164957397958734121509021665418849577837289976268366658204354367671665000393704795201855825679583666463285526096330420807356311362724296346710141959858140871446581824278241303182540666398191822697888589544121901080439008764241080212217785002939908324015168042067076638844544142991374150159934044125118962160640485017448098673088462912963743238255059192962022011395147396002600964704388223746747738350514686621438119705431387543879366205427897084902160903060647074716886035343447730015573515718963907098897472446165003871144545248386684917900441333225631663031145335027001134439015666482796012439666502697782363843755418370124965847772245242182603942450289218468757848874005133480500754822931511914362464816402624859970451196296206786121591723708332950631612469170732182508018781006684174305402887549329410904617149579521564293808009560748250001111798807396748581312575698393699833609048033030675105608822338423923435330233823304518481691452551205006167795545790399946691924202214464342612730471843841741361185699346827449198302414752421875041077350665260503598486514140333713618016852866003896841499026431482792639639900310841930962616552124952681926226840804932045305984591709068952704076077420831013738601901434196788693198123397390938191459140581013307397255082029420688599321145623149943495472625206797443829778021179200881182413342681609624662075170937557443254251865797900970112664807067380544637708418566543446590659866444366345137216056107679327047366578221787277485119726572519359360659681087939497974968653907177169509428274021414810040958362089292302142298134572745510312569201949311038424301411714610610027269098886328151565958239099437270425723440641806084084634267580881045854518836837578330556697216495641607003286817493566821696386782389426380388144456879257310813527284552506916494520052705319312026651093226656486525995589194975811227935792602596019530877971461463508423709832233251140454605709575732484325880759217776359073944315944502387275597199392599973278209486748073199037647330471111628432455640632671595235331673440024907558329243862216632480566910574158922010951166530656317031032469407568639259444433645017282803041636878891543124698557830435931276922928548753587336032829185700065412498230257777811255727010993717664178034023380604036238946803529589138523375348621838636626206676738131240802886474164776715827770028340268374213967941655900646255339168148245578755081025062477247556130277668062982368586103477219921438560971611450355841561456283980059030296443055670867614018491312065686086766090067095490323642885266230059034751428824713332842602291813400163621030428242025349916074979337449473958263873258425896869539631559079215956389908370892987793258356873078239798379874593213491688395012650419019263357667184801754615233590185278639645103212635475166423277314284008158847700102762833277189146437080869329299255023696125155888805056134864749337798605866900488118520192696342912881647789569770488220562821528030496648163668316300869807711501218495764882801187027164943140981738739812461688552248425517692951677548808886766774697551106585895828285279753781899073522582322623023184575977825778027622602806916019731636623976377294230717273089819350623966559319072130119298128277213993935029860078748382867206122486920582702780875486853121700535710614119947034836456499751181791263022854855198914036233627247259658552024191931792467135411373740874162686088456295579995126239872031186436604578128262182031397185490335859373046422672626967128020008777467688644233317057949289095511417494551961700190394427662732341654417585802761305319680920610390342503729066577587511871486802061113561890971784410413605023292959107108728782329651859501712456319875453179786212557940971160466086003714846126575316369858)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [202658685797677964565374492369165750015582341417909850247577221893688773416516,271180036974392908297564157524103140933,33103021987555305858152680596969031,271179956003212031039557772898600752712,212690516010925636151978058582066206281,30505942510100885079679265815664202,354244615838900884223001227105633670731,35537218121317955232211248051066445,28559851265248772599962280142050895,30506011848043777960030401059362386,2941499083746621057438617540198,30506001937267399876005604162311783,33513239595824070777984390362027283470395594726555873629494014584440016876359970461313,30506011848043777960023795399169666,850780496270947030184693008998123726528879874283497432058440029832,305741587804222453913786512211288921738,44218158821613624406017164292527755,200727545178482882498184913062997464716,4516285765982884989921915049614,108524258173145936690587489860585418112036870657693,15353368413075404895376067704084535438427416280378875677085258513064107968689929902461872697874078,4536115777825355249546074101407,54455112777958980425376,21905774902143333542426947486848674,32291319492581300620417374741436067,23853123972658047252902510973785764,26286993318060046896774012997834405,25963197755239945819331059543709350,44867007691916920606535989697025703,23853846944154740722340325673244328,25963197755239945819309065552828073,4437082994599965161911707768490,3644649025913052998207131883179,3723877189608053087104158897836,5199430377267353556949168985773,5239044458524485725745940960942,5308429557937433653837638604463,5437272044353652465894066198192,5476886125610784634690838173361,5427395123654208079483262867123,5278660957928441062175480714932,5159884007073343692401816245941,5556114288125048972284382123703,5159816296010221388152397010617,5318272621038750063339484911290,5278658539781617894542712936123,22068687852418981315028874801878716,3248480405686318590380841637565,69453021139386461323086792733221624008685185339428048677980929771555817299211947282222940494001379006,29856974740725743968868964479964863,3723877189607836898917606004416,24015571384941455814010702051972801,108524213413721979591442900113575669928010681784002,26611719832346299201820073306658499,15577564092362419610404890259658436,19473312030734894866170728116917957,19472222525010833725941464854566598,180786690887050145741343654714395563719,41657524977319446616675792362226858838780171884233,1377018815095212671564847581162046185396555404418619082,14274088619335996136739946431877354068587583179,41657524977319448158416254658033963592196535981773,32886730854124797821054468377034102546341315057358,904032306555553959089378686600246694100966922827077328,1101598103331327228727746741793955790030711895700281043,48552154674371923908310,3238702951454530858527683449885395787254399544671448358581091882209642322485352151,43829788191502278694616,55635704398676391728857,330041766593454182076880602,44867007741484650152229848714680027,3723877189608053071708310247132,4728297049179121278206568344148675895746467549,16415090908576953839179075725307866783522526942,110355506171332270396523925940045996997198638978783,6669938462343471475432667843990904493600036108279608350432,107872386159347065404812297706829627713147262336835170689193697,2430953611362396539340380868236401094297677196968004233141626540062892783187367650,212690516010896621932307325074059073251,108524213413721982187621044777635611778373124200171,147921308374695068009230443692293991766782298576181569873823104510279788768538047488502322093066065644,1053717844979177208324426795761812552790788022872184557,25962752096817538832985289760184047,45515688268875829607345478678320880,350926495242691863256592653627729188596,359572968685800409627670015769797957367,2204199260096082107827776809660457701030114639282773513264934063640473647755796659535907886843,21905774932368840270103697900541692,18056800338707104686620648417836479661034364075714791634724367072518526006287115349722787968751357,24015571433298341060680873818593022,2700651024622558960846742299249443842987776,388070205934956382462777091,33103021952493062383989320865027845,27098557094836009810795287969994504,26611551472500956498200064340236041,29856905399157844589200000361731852,30506011840789337598651277476894478,44542201954304300019425623144568713,5279133646005376947520297605099,69296061313584868383648411185688727831772011955515268227922030777411035303838997988095731067291180526592365533168,15360886124496779189586892090784468918357308616692623825024103591988927619521734350833,4650379954429028284818075562009562865235991718166334223354461916000435237224633385861888085443360777366072846218407548927]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 49613387212838232931776456070157438325212104643169915225668003223224095969479126910749005688375788969660091079751864958386366445966849452406763313898071214466656026009509899608028195417311268279742165185621114164616146143815627643108202434050952745100983799864953472837849682630850909860782706734560323477272693980949697090757915380959301285220211794704382875409507493261350858211462300512585921070953582850455563685019898230212610614309924104446833923829623628001031123567689450779496338037583201764445505304692940874533605036504226878712282917853573451615006494529197934381364142449944788150616300187325355850597556122489297374828218464695919904032901896570109383763280871746164754161100247586932958232286993143038427987404313736964252968938251993251337618735376414420167096996982736746524944119065514374089238498580863576113846124570111080351913895435477899980393597075467801029023259838242669189059430807053688297522954430877487234668083310430979146338691031173375940876127921016975013065890144840883626341322842686450545164166602280056486460998158544924997453638799084396957770930743288900380574177072066417292573087040374348292404335447986927461997535867348125736934564668539965338891557327108455854535699862255984153131900567134936830118882226910566198333983642623637437804878373721941808092800006146858865885835467774732798146202165592203259520256997273694462916784836721672428106823512498312739302789952924662223577498522371616922084544556402030257061847233772112425768397757139549915476469221483840924497384770999403459187805164094427569716718224796769992677474205820170872841994236539772353897169271442846593478750027460032898740205651730575932879581340113716341642016953795288062518245685121320404524192610045149019032633058554890757445038186960082445399546713391852619261699625679091217413369911433331484373355366172978648771291454806707933194503408756531510267631715793609462586115654488336080842294144709328827053956392647737710203658056670594440707891511425103236026401024985152047229064241863478424007449245236826044474119192074649195531340789393278432741218246899298935534033806298217458908684492672420410174832484686041381516721631102603743235257095254825580635943982071527008146811735949041160522109024756026345983116805665621731794818478613907996566074241964250726053916211026231387625394959755367992606109621134471425819044213679665026451726875421131296548287360715923846574305462798897248073374667251499064329714411990347325456175476036413957872578558560965888153233021495358071351123342566106275867669049793743663970439136704920168351315556999023192320844923657581555925455450281929620395456050669359625250069476963828356667816344999563276460039082975360803527534997326199957254578136328248615340825561308359587448015474092527425348343586847429149241329275916960539248713457245647959261916640958808206262736483457445808935432807083322124450499821502975954446374438519696797465351789560893102589168848872831096221695179720237516990421235566530446802959264960631597197613291779395195363394252654864395060322080597407406913856034775379201493156839075305494481304114759007142540831034193949260262428644864920551483485662928190692656545788977288427492071891268014362626852002544431816817663672380)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26611551490636024402067829469485069,297767842154864438412470994213272983571,2901971893439123215611988925883110001842214,3495972896744041673226151106683,244591987919674398055284646012853328000,244591987919674398055284643804702349441,147921308374688601714272453103817606325833070915315846504260357838263043911557541179441010787045906562,25962752021863399894898354881599621,24015571384942783979584009139689616,666208711785420785308300758472075586334371032806478502938608258319621741254655935228500957973002495557622669049895077,1032591779732478683942063499705936286109002928026642346023091658379951357439750583078930057499931421284531,194750936535881156862761511874672274102826211317944,3179184781248341409571515668666,2703749302401941072917420939453,25962752089563983933311912147687614,212690515951490011878973037893922068673,2703710616775713404783830341827,26611719851691621198959957067962564,289786876145961771415217476801295685829,13600260905192108358069117624489659087817270196143155185029351067400534932773528508615,1916619174419807798114132887580367580010696,244591987919657472651088220817162934473,212690516020814654078954333288272795853,13600260901570955123554645264553264745857519424270803145620069861361880745861143697614,271179956122054274810954279288916678864,1532681162903986071747880896157256026772485174479165649,13600231267845459499888480446879782610370291169278068183221077310348133558933591791826,14632385279055959854344408660642275747239136096360575135689542702528394409502440528083,13600320207026827260023542858603236600373571030757223070500719206690391341609980631252,13600320201594655784117810387148266150877405080670352399400241765834891208972308682965,15360886124492361896680356279809388391143388347227783685125527590483001737254990354646,1786191605424784672076802365673658277273141318341430444809150308022829355632793815,1875119929959043510162104882160330590504452666564642397991453732540906639196264664,14632385279055297286695116766518682010676357501917139829228214345419098807176955795673,1874184511990073232674664391206846267183099232993474099036933154685998933639269716760478193882,15353368413076133440674814619615549279293733343305023195305577176990553989495294250607466432796891,13600305374782792238136648830351386082818910126882732628669172015571663824111722928348,13600320192548398812445898793573638545579419752994850904265999078497665655393948375261,14268134859953942547447749403537173487107750524201998594079975157846294704352498129118,1660151909222308108447552929835664464163053745291012129823526018092942565602072799,1660151909222362043151031044932134529775052533221561360172515219261399729774368992,15353368413076133440680242373798548475954213233227305440986199207521755890934643824857837360748769,13600171973246420864716559962036778073544288112922579933666887557937362668577580226786,13903884437233201596001861741404280033267274966814256596182030534561380298180108851427,15353437672298903854386096497087935616750505917506423781416043775252733076860287964189661291714788,16554881498104662636035525245509444503714163096713447359339181232784104827295851922170429776697573,1874184511990073227246137212616809063559016618054653391564228099279214410995517263676484720870,15353437672298903854386096497020524229742824690071481682042574509021559789027647130618397135575271,15219852927042962379685447876014742763118623615769971283581766059912600202349132010707230899935464,16554881498104662636030097491326445307053683206791165113658559202252902925856502347920058848745705,15353368413076133433264120908427312772185190302748997092696298158389557890970008874101026135841002,1048269719287746907293610250620379115045982859735749364667132465541550560249605653800714366202158579292395,2020867017904716380201864666639415060387934874768114580768292742032788549692091668054279297260,566472683939054900878973907741511827024692929920062715487412736672468183612810165880888148478253080318817866195507437,15353368413076133440679337748101381943177294945406348087153959400899514739399520263701090975979758,2236776914623951986303098112148593092180737024243423207904623701255841795909999103698016508143,15219852927043022999151860672357257580161016892081215382247319749031604269380756036402952997542128,15219889597669668667333801485240774483251944850676065531340035212441271549514961783837701632530673,124680768143288815176587306086213001034422416061229187460196296734859367894921833563682327454323677426,124681035178336445137627009480666116334223020244956599685210462550578596344391313325062479639623080179,39593719901079664444592429204674805,180786691213895330036846605238414874871,44542221761342714561865821410531576,9048371541767018642498961886928035963296181382348410034431,1481004571746467187767210688394810408147200,13202983128245516506623520665225158532456880386,4437010450491282843585693620483,1481004571746467196229691425695015607834884,1894774640644612860060940560355560228559127,30506011848043778176238358954809670,92608853171966082405104074366311654663053348286880510979971433,306403361729910175763765179780325415371,15387285077002042300509463316639302372886325674622644664495726273114547395474614854200798591687154,4565707852820982543028734695924,126052639350800731740119454064094044943860785812630743352365603366737464852351467710928898792844532217,212690516010925640874506688630482311674,868881046401480300301527326145034367849872626242371060651994126847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 115914812527223399860697800234103621684743464186626190895232654214686473933637321140844242254278459073506579387599667301073343521958422838892669466760085534777922454015638175607143970027319609687582516963533272102985206472252411034523393042143462558422873546408110059905760172817923665772402562733892042274228904273973165169733554486789041965511920072415739787419930528801026269293218077765363558253154704406693604031432450822050840466615362405126070264123397448701490684198043918098057404672984756380248446196722441415690746107345792689228759329570917705458216493028064784871512819707770895075024469260024888452350077600089636894696187194063002940346557827891668091595787544307588013714423157119245045877597778937177533712789169133477952329991984186645212906797739565667959373241240763724038077474845760367809774125893457638843323171847904226748187420444705993487742408904890743399208676341140216871612702825376628483246691819059908135705367406575874123897339781574041107762412313067625970807293343852860143780577996869986333473420329724030115059568486282291087472434951903264279196531807068530237352683502968379287174416010143922877196423126074891471300740894121406591363812035662610031734965366597084640033941150556421702694171714545178489340871241149426390831558493498492782504388833803209085551695331895053405312271843767342555618038950963713621945091970299361219427038152948000934116769859452567367868678226110325243171076430394971275130792685813864200777864408621239659891394357433362888869479779275338735646540972151039342109986921925677117742586260212542697853548354801252582490997580147674448018273596037639384737010437352345058721625238202213636644453043013583308279029943806710315248775752783499444920704394733047723903975912096764549852793686396586264980745253360579289932026408714345554537415484126440671240940808910739438458433212453083976927031700619887338773142719153769788105402228769652621168310446425466167400602589636842289829385068798667289491967376009464772529113579360784998732667464662732266820269439237788479342405086191172153298354431609983558485479541071837699325901541103664548356193150151486068729700350006370255097686258636876796698412371675084662794564428658418278104893366259090854580250232104657717342536902256916536334278619344369274180263780757050525514225720207502430343519141967299929477478293267753092636005331014653774238715435385652921059889508517387089593116104262455962547177853222227543448611045615023876469324282848723812001418983089997068310218376649416292946162585117440482625972820514508723130853263011269271799682413006556275207815810144325041926258385229447736994178391693335417262846843314706175305599038841471372672098555183927490781662792149973771316989930808795565314841323855818200473505969050545777405390803325263583176215412690913541825136265957539372444260490261545928813356187836853110901168875585351727082419764835897816919166070961997463099831417792384778272532016816770494049931591779299788046650754332461766409996288846941453981984806614784826967910479566202479949094116694492219438188446984571925088614385636534234946931729238046)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [21905774922697433659117078279461405,16554881495120237424343912363069296463783133790043720709371967513415120959075117797187139131251326,1878330697876225866761409096269446090440225302077959477546869838827452759838437490809794304689,168448947740213505656866623337489054561876489706171,212690516010925636151815924593944468156,24015403004543193477223899436587710,877108569188086326858592598543887985618277684290802119848149228229,99752125782009489842670684273282452564096319593162,676028850825518117012872359786610252469631141952925551179640344410362089342116904017840076698666064653234736646429387,116933333969616434252208668891460359412122296523468,23728934877907250036687133182407866278515841742,23853123972658047252902511779093208,11304204977921607134559253162425660460474564361736507464413,960911027232220818239393647272359377425656651473591015,348271771580987055188166378730661354216,1379907833460813408123287750759548678117379733241043690,7847263242607742227210763747446380634049648053007063194359,107068917050387563242925899095298320969759679980099353473817337,13070501925280988139195546584099723104086969070182803282690,343610791872621556206735088097146542869,5120677323338031513768032312088,904032306555553959090758058831274533177857505946245914,40242687687381390649757184340433697,2814859607345034342104000622520375800077090,82523053079286879618350250725941303585181392322521881124114470319057136700230722775642155663054554700653315332899,29856974723800044570458016686971684,107670341809546853618302233613796605289538512444531212737059632,30506011848043777960028193713593137,37405200377614086661654809696672562,29856964829951874786137994779204405,1412918410965138378109430670095694985932200525997808438,233962301564954213651421284744609405751,15219852927042962335215854762544709987957926845412680545529584496543142692114338741807867580488505,20563339771269161309761520585585154725876177738,244588336937369965121498335066463705960,904041075565377921906117698310321995563766126219631484,29856905399157844462984860512328602,306416911112350855355029450992495664027,8458991859568465378863331686495473603962900924602181043650033174475980837209830257592315291537145180599720865,8458991859568465378853384189591030055805019392843542830797994172025125140032663622129515442627333908177460154,29856905399157844463046434238012348,354247699230681711719838945666519899069,229799665271452259479238989416666659880027040967802059196353253885058431949764,8458991859568465378863331443565518534151856936391811220294703076569294946816530256129161845557645848785034190,8458991859568465378866812706220387040646944612128838966175406269624876380838613503967413962036733582413765599,8458991859568465378853384189591030055805019392843944638871838768241991878114033030781531950630574073911024609,69296061313584868383566923281129718217154718866174302869897168259056791511140835342123228030130921815014308420592,20943815436514998517398139248664994180576560472841596326426236839232729259714214311334456362043013673992219646283786632343118952490179583]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 881499352751970627107015709972793500926678319243161281360992808780680763951739514404711141065646717318823299503931035859406251586588921786307277689259106190942132981176634960336500945439738992935154163401667585987240669408834906415440323683823840563523389318085281002509433522283680436625745602660166061293079089341775345298201658338183339964878243135821558195365066416929414902375807884733333383626078607672450056513535246404950325824141963850496291968179817597189188434929468809143218775374197248716037483130713375970196873549525540790154928440321043250921540108872125447977812571191520581048896849763162801507278305441487795077768249236612308813712693453463513324611836104881595439777440117840000463200318455581773516533060002329809567576475279210333903025381155992320845817827537606467281175180246318474524917797721142493253642657247367971592928747686743585501075815151079644366038455517331873652395914921122233106388698218888223798038432609167327293312886077843482477064792616137259947492579095106031464625408308696400777705450837221608763207678739905500931293820481587653134041817355303232907386739032831466048384302438441918040649913368224058058361291136304684357971397368310526924831812798323396709905716866303068792590448937192560431871698302630756446751449488226082273507661792405688857425599381796457324331653447677824161409837232830091445144267098211615013241195285840368070044948359974457321431883204049312386797112695619940084278067758831564852134424786851722594276943221288015724147824621023562163966746979465479196698520731461205998209932585242642969746370910211380740894199913694134279785345514940924557955525679933609490675048519259843687070149570775531365391036837552259348045225642917429097233044957680278754447681826754651772320733374696545302820559561623359636967008881883242276786243072429206520987598873095996049979413594087496323250665355687284396982459338601057958068549825050047271494239293703919176255073380870739766740925906445974250536570758098220710484494932445282404630938198271707987400349664851680459645915595020723444439055027042142666635977316163593473461226407494076928705684180954878836809829557743003994518863642165046445217255200341555335601213885186857727553036282356014926874578855001802740178384920119368479816621341342476474218045280623024947722607904180997724018972910045239598740354802444729190274011422275163333640976702292632351585146680628792064023790028811409995628455540183357609451066692497930930457509374714295020482032595587158522917081235851786916738928119256395724248348263515754909808848415947846049719306514087608819608966968866677488084578432881584448148285724460375093460615419818304231344011374365249055227029148806803527319774022678831475891214920933370020835046677772769212513498190995107787752108951985646706048746217599190660267266267917915207713662124328041696559569905223199923265107864111865994722335007006958618255517220127100783152802693524916480805162623539377606905337)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42594090240179210680047847661018302,291120647460922654663467227663587548351,23853213104340875800282303710731500,124681035178336444773324692001408419603599483685589331971421716703236742121234520767162911021598874863,960866084763298995719095220484887620528316991672524019,6670228798411354295501745248249089763760267745608138333429,111413822861731915136603836264863627967483359508835177333098529573744360586054349438950647,38182550829009018212656006539324969366032510161653076509703490107669196443742792275296825725122258628613128101112,2373964665282911193225364101751031268515066,38182514079275647854125134655664495440320719365378753107548262016447332724688074374473715130708501093990103358715,312791155502564727900130147739320285621950411670180487100572581218817587477166218555502323006323119986346336400284924,312791155502564727900530669755971111694691233314367832523479445974982920767550382795297165318841544231591316245552382,312791456391235156869758797420234835426467420061458439116680036515699112734306083700149942648771629868121797259533567,38182514079275647854125131671300118161426488198821631934505576652882401444559114211416019807121133706401210801408,312791456391235156869758797420234835389409428156054214477935139709504722569226037202500086381315146798029091865992449,312791155502564727900530665678915219607260340924544162215842198831443396530893795218373482748719987722842703625559298,312791155502564727900530669755473788458281446672212438756800723886440169531968757176403166462797325299519739429756164,1486422505706690099261426303436771876248837,269415041646639487052476478322663701749358368716332295,16458891953818143569227199245614054489710501138,16815703876996580739945405455302284090326228245,446097317110909466358947095,16955440185878486160353576530419652574744019182965958209447765497406833638582805135744167644863768,10073588002547069823866487570033034002364043225180147666909544979060079255889284337002259328651698755430620442,312791155337426106947753660938412045204682182845011891558198810737240321671426043618177583553140919604989840765066525,44866740315001141342709766756211999,2373971310124390039708249346692825772104994,15219820329991310438944630579948322738216785991082611382946004102611698991699498373789942940802342,40288013329350044785959,904041075565377933209342845938665680750456446327725353,107069505615490646057029528997785546517995098511407721356565805,12132547385307178685761299984929150615064681775,13069553010992042246355860416995210182237063697913593568563,312791155502564727900530665667475995923542502651294385234449418809198288944629254315266526114100218455876962789465400,16554942610675922379842045471163244332838977271144343544138121438787775487974973739058844477267257,2236791835717485779062404633152955554206879479418453819765384455773757959359174739440855194941,167499928754838755050949580065713986883,15254874927034835423399387273850754781453327684,4446984096029249006760024448327,304684726525559599541820747,30506011848043777960028189687061836,2221522815901806024761582831198841428778317,35421351767334236495183,904041075565377921906117698301859367216473538402983248,578787013604463828222685492448410545251153885810647629700755138510263731066351962044134918065790866736902545540160849,271179956003212031039557772901821979986,126321206203173356577015388306106001830610281971665655631147199481576886172589164175812511597471046996,904032306555553959090758058844574930838964656335494485,1043082288383247963526924213673594596340350823630908113749511058682700441348238076764049481047,36997254528935653899748888864333144,3044563282900924996258757131688964433312648554598716664404124084823900243692689451876064586600888513919193519693602437146872612232537,850780496270947030184693009000118460968403774504092543313112046940,297767842154855974751142071091638738269,244591987909763624186083913830461119838,877108568476969493647754422657584486532566195659043555256364539232,2232702843824794550984007409239357563362833548149385892849641556385598842603655296266698595682,42593902055152119803351677825883491,30587993181949348858080554236779878,383170293290869442001570687074495608298949351150034285,18290423935186788780390522979573763318956917457000908502904990626459205418752992931755292793281902,37484250250169572950358640015121778,289791500822568000662839569655285325171,2341300879343272065887741458262062045502836,16955427957694749264626670721619948935418468542650332200395062505967590761768929708527211532885366,40242806535670381890522439967317367,291097155105692633831247719575641477295951338257320095924710498097185711847900610936412897393628187151571865105086749362803481976,22068687843956943137421666868927866,82523053079286879518172895481763946834671770257925481919925357655353723766446607757292392103293182163966199176574,350923493178663382704348382329758358912,5486560503535783591158812091441884316251037057,5659320038671853608644037051439937298932955046617292164338260455578005791049301230463825484496338611937447363123420962178,555406625929409567760572181243700776639875,47488005385650867809735789113038064164942975392529023827896601538487131525,117294695086869232311560892440361669062061644160396,82523053079286879518172895481763946834671770257925481317225502363053786318518452357501769086708083300060916456845,5538028345962919650085136991451094550387850723119024077474472479848630205615213492764502480878103801263685059786607533455,47371563053654512606610,1048267257963169281392100254918239176978454526581506034819538168451162757484443055145952461174009309011347,2941454345225658593522458631573,117293223019939310667490138593108784160217434791323,1104537541719606767881145787784713431365877260693380515,981873342138933371906910592902893108908566155469364644,11240517564073024765137354732142637399952367018,674825195119875998752020584994662851143955853468960239164084616779195161374881063791400373537970576832754153821871532,1742442458415276322546730273846432054681010,35537218114064400260445067332001203,291120647708510662520543282644217699764,960878143445598653638563464980239820770441930043661761,1607519186605733576692537134727423810386756514615500227,15219852927043023102904286506084068278010834884898068087395803291158716194507488194792347681267140,340174603066268696283151367966850207524466668227660254850737586454299049827786,6154885262410789754812506545413178521960051613177848864205,16554881491140255010065111402440934766965191880864742199073072326594976623461875307305658294050254,203420625286105686163657986405532847110309550354849547424543706228085189608099148324183504,271179956003210821818590253090073222611,33103031854804450847416890883317204,45369565803614451918645965766170318101389491534868041083260840296149505041444393930034743308679997775106854863643726779096533,2248360270018290800717692247512,941986672533550431836393777442716497485275,312791456391235156869992421002288684929671383655166497721937909268195186381154716976902106784671344923128809903988188,348932653486757012514218377358037032414,33103031852386599208192030580415968,11240517566731724056443596853365497761901354467,20990968330340017070947774627505557450939053747352306248264122704302290911779979728883058005731973646838769502482619328208356,3327631275988789696612985966372068100485710892894660311763395306727719606048824808,2539937398570966963639411712870346022270438997642132971059748873284847150405564643328171746671860801024065821985269921902946194398697,13167719555614527817531649824205329782929833043260092816874,4620119213971251133838162886082643206719100990300398634344082708975719526026724875500565447814294877255138769127715479019,877118412492851883641872908759770636015395602715381948600855666160,1372167394162275419104699506406095963332084,330042799611146500409761269,348268039251119611297962568813996482038,312791155502564727900130029573328928907868403713409417636987926347030409220640153222621703823245511632537344016489976,353584464723875827563219733036420636154,886073373097388156661730417064471518078129392715046395,883741210968118150140745047239067290307693194085945902905084419583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 88819496314806463934224878012587108716769752947692071429495583602146085870407865106411919485231884189214191068267205360050051562232708954925850472430398432743046917558280976636466319017825353659035338707043843959597557749251353871118591561824188620895451793643520816758397250222081967616030577946806357192421111422974309515422362229116317557376805924217146408965420112906339062318829413478836602030127796439500630387899497846267152226826592764350440457589607432365626933865044375847289428123187862768698941322573574137236508551687447220255338662629961689570559284628085659828252702225553156009063314876536255240124017944783686725143327263519964736212117714323180757274873597092294738738426907640746651470757776381577576895801262754567146560584485412936755804084297412683548000769868810082195829546537441675923780547830182501339779264904739784593033522322684287762822116893257173864340365681822802566555750626362541996967800766474641128912422165510211366239374629279925093621700551731791158216304380037897598479415288696919496606634331811974496355054457631172615764361980583139308820484304075070679722958159188946280237799918352516362070065573333382654955484551570972820047976044784576009341896824521727239811194669833562420677299249001075816729576179562373258603932761941363396577242847280359574323502288683793163666465866113087932800538938858982431563725307433048939016266187419221248116975954582996169723118212569159500142960983146611331140705763755945676766716962018394326856246346677528586020591875204106172088658171239312657578112265056444207779056981849330828554194186553710635683848131790945583319255926828813692475456621668011739844579581823465219603821631196064482903654361862461943190163369218289384027925273923111239106220635688952474041402369394660774975007369049471914069906641212490251615785703662136752698767461206146776909396036928356054703067448802205310956839053091880458756064069209111452528785346599235982308713855774860309647720634993555135856639167985743394214296909576534385898414706163612196080025911937707003924658288904645223725564415627734682656673920664247970558810935593172847013722530189707364389022807887947164343610609236511399130474730144076881383128325466588438894356237435085664100307482849896385785171309327529875747447837180527701383055995677285583545116005359450703830511163343424104124319913775101012777439633348101099998650588762072224799048926001080939740088502078003193641885705734160354045101684517054064596834833565432262584851511083477136260122379353930505770259610481111265818585719396989787655652835420878533537748671200758948438654357972314103594174597766505957001053682953776900751696370718265689715115558881824322119794668631098729576595479953176818028373580158191388779694158611980622936013846113114948290388896168748311749344069174494237163669253647718856399326685536334035702015970330968441466194095043102873798567738676782643351608228139271925374003043977130272534359238671917024209021798827682385387440464619172686372123171514031512632482997241555682974747631416811924917808690861154407907124073993521547335291922532355873306302869093395260559610695947238159147998413049602743643455029457566470471721305727598579648209605376791548119036466943376485266142991151037791250742769712147879834777476665592618559558104413424080591726804456081466571714157166679837729267057193406178372946494256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1128507268266659985069424038449889993889724211835477506,5796875657428084449430638319462654316847371365659859237245461354257923,2703769857682865580741826780678,426754503997075399563648519,1922010519276003447298290273550874313858574,5085179765047258916011428637939731476847336976,3733681566197788195914233519633,1952131423417323941584861722945036449404229411641189437104016024114385151734660745701556792899590447528089037091446778834862666259986,12177252340817508617384373940791677836912238100,197405935978098177416615471339745058327,15219852927042962335215854762544709987957706157074232690301223458009116020308890266482735459704344,46406691462432421990694970467534353372548278984220,10986071515087738477070716181938836537058956404281188490786,1023778252741565632822899702773044171239086309555412517,2069755882065244886285372515404526905915473365052023890493578270949953150997370708651046706726,233962301555043439782094427577488285223,3723878398533908756916214210102,16554930388460064372925529737764120203603361144587576087871540688646719792032318163245196250291769,3307929332865723853856846683706,2562387610756998405077064035091771807076432365028776529140557594709955934357764526750332124213653658586102807695741525572,13247584645229734153758707199827817894684761678,233962301564946960096413498573700243023,16458891953820091007365321505732923086862392914,28559851264043388645290593989172819,9024147946090807689510450378635171699385282889940545576532,35421459800942292016727,4446984094996231338632289558105,2416733410593332912086616514139,446099678294150901181554268,273044056960931638953014906268138731620097885087375160706665185131397569024548411606670941,25963197755236404044468907309571678,14318020388176185384215104365935133688061861471,2020859557509794607463746034709594196781218675432675697069116894721062912060569649839681412704,28559851265248772581945684219928161,29856974723800044570442618154557026,29856974723800044444341828588969571,1857892203008174107754682805204713533988821477589249051961600750736179390428952894681280257636,272546733865325032823436024238880532854392649962454622995006253339682089481568843521433190,25962752089563983933305315077922407,2896598495838287357994034758253653700910696,23773307682602680281098817367513705334549093993,117293223237707396938366115781551233256313145368170,134831242885694185532336713774964105927578001448556,1104537541719606767883174048556956258418388207726075502,2562374063762209115105929519959164049067061846260740600647118695419378184758857167758579195675063924868278758834568273519,4549891071638355204385110300131858758770990704,110356576607101798487468609123372257463435822112371,110356576607101797107680383093341082296983585300084,107066489577462889866352630024235140246282740528980237018570357,107069505615490646057029528997785546528875578533956164713029238,13143352271673199904577909376684137784065071216341958270583,82376122451156738128908762816670581839776418455411413065445326074652845152147558204155734932850098817813807931000,41525220100862877964251875972515894473200767380016032960054335772542738041,3031203527541260236328644244749827056381339732150620467822383891667461994170588794,181448059778648693757498328056246410875,14318200083846341834907335207573727594965737084,4549891071638355204385111628441567045143862909,15653814923297416628909145970093067526316075387757064500051211046167907298615083415331404918595198,38182514079275647854121057598376055457591397266093025356427389814565045278299623361922616637369142838863864110720,2384853701186640497259070895786671510068865,1000036316531148353163820724809553067938928543591414597407665566702905478408053532493866131288464119276960418008158503394798972028548457959628420,25962742186043669632255315518955142,40242806535669791162333527121763975,26611719850481367213785215750381192,35420883234627208650378,13470597561009150869015588264451101484585688715,289786632727332339136544192658194996876,36429317316824530308452022712278674,4446975634582358083198315798164,108158837879176643950506191402753393608966096920223,388070943804739122054143649,8032388858218151860399957738626723,904041079044299659270721610646288515941388932276821668,200727545178449032575235703445299699366,9927175895312525392951925650773939864286048756167539256327596851083890490441476620644740868373871553843601064,15253317354062245884686844082956963530443392238087345580536600001305450991133958066628575518826158,28559851264043388645290593990745782,107070094093786744646081890695130835763606978691061906827189945,414709737232164264875881844027664910116576364561661597472327999162,1644360053834075383029894745736218262576828,212690516010925640874506688630482312893,904041075565377933207963028057686032226135089380335296,12388494593750052339097813351132721030134810075292155567077029287850500270123302727218757215233553905699185030055326511616228576249113314684605406914,28559851264043388645261990043360963,2417939932029701533302725741963813151836050041643716854203045008717798945332561796435465160996732799067955216310338346862075969642180,3724022277234905742811974082245,8411394250044636444272055473587302273049054490170843287409946149978991472912856782090449750957767,5538277075636529775225337584537393235965547404602839366412095606713671306189629805286475452417279676047979949419499986632,1595476771219569589142471506156338032603936754256420553,250567915232603412913353430185436880589,552897581957239312094743880437632346882924751066075338030842302674135254514653875996339365260821360514777401188785872,134831242798593200716016781838597741825683110338263,103856217867581424522463737713902342651320371877544287969550041,1408686809527020146678361889267724785185309746203374774094558918390676644487935672762056884642953903588206968719494161420585223167709,13045727517036986792203046685924415822942896730077643480798,341258444614200919314232775647920908999312860864683743,271180037271510610378578591142101393120,36347989618887069809970804823989986,141577710989310064100982176455871700709,2911769177775985800064543071975,159522208010750405368408703335570087657,167492788663277882126284260367634308842,16415090826825213277970149656391896107605073645,24015393153007870083274670648598255,311059148824475478297567515156626939632,14318020388172696730525442357800960131483148021,2727403084962364701915673881366354912489885886415628907795750871248656306146483967,340174603066268696484018608537832042826643364902836038234738454205270805552908,233962301564954213651403263748223278868,4912451969686253803995791793941,35339273541604490807566324430217932508003237424806448085807211201796611866,233962301564954213651403263748224851739,233962301555014424677034017337763700508,289787362894078070596967764326000238365,2221504870350406302625161279719902338653983,356243407552692432836389369606797598497,25513157709174282682218376104739414928141933905928956340707109,196739780002063761798353350045605306151,24015571418791378817272311907098408,180786690560200124561358153000472157995,233962301564917944548541147577282633518,25962752060549764190503218990456624,290370052970161854091564477485846026588871671232438066,30506001937267399875972618813480755,67092777696062527427286721704609083577891568647073100487302968,1592496034794521382681532068631805948381381938056863545,244591987919674398055284643812219461434,754338366102674233745797533171768825845727797384355655,886073373097649525423675152017107264102101312036282185,244591987850332830451106925424691027786,1592496034794521379358462059362475194491624354978275148,36347989618887512621907166960295771,1408686809527070581246292815503636603533823324271179162772093562366283638051790959771458065156485490360350411436764947042578490040265,340178137191841320458717769453742411675378510169941925146106879228416272637902,68906442102143119344172874272719357309377534346389346227630496380242739907138229151712579998370078674,4624255447016367252139115559030073282318327300044339561445947750476680636198159356505527781673468632231944154,15300177678186838741599207256802772275087871400775713955462034340758016843018915651564,24015016766041863045010915011600365,244591987919674398055266631612733235183,289786876145964189709578563828674338800,50623281258256883425864522670696734421875868843985643545829369,369127925323719341001034049809057857912004096098461984100657539929383476174847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5453182661345570422967967880327669020926690283219968993124904338703206274661933133367023092308244925357226268217684906884405707643187410731850131678276012521638706713203339172976133986274803068779032969017258801524815454752718043715381498338848472125828282692488749864683446760460885403093903337444996984035750372077384802721880182899227147577408908771479419541033263039000718937203396905975913176094082154555487738722526840650776721225102651436112317988024161024440991150142284750909586628986421664639121888413287556190382826988261537658879048242078470954644306547616982048705848255253310604210510870917302481635001369694014688403879330335316751578095256978854124440516288933168839616520911028929411790467179509047538384182437688781408604846878446547385755799075043243504656183283866059742728821893127821810255091892144314190471228648500342074714367199167465089877503770524512168588791261219638024916874845327737448395452162146206179174098810116344682665191869206348749722046087486202762501792413610035419241316252178160087743540901145449591209066962614308558368087484467289651993110535431395085533996335603730358298367573857734766451149489874361323840535369486918525752544040620202811688908490668236016693522419659236451020678116175832713080733272637036264723527031712844123908814416880060625641362480630834548578386690910418103203500587380084790566068468332725624442990594296795378784235538529262727156804841625510173766904527377770007185395385992632699674750161517308345321662035072832971717570611005399017759396424567098023363529106412993323963864194984918247189437748371581934249648779499334687228389016668516801172970114610720961318850552648757300209917576660412015236530157404460224306875735617131454662178745614130515348559246594703815048982399403301781015194929963522509215300610350648887292147853635180621320907151138190016607081480451590624591129827250994888752915248127332274675867749985709921177486792666453370572087989644994756023912024694857449429152912031248153890179133787092382112971941666384732479167822989801662925875662528838159211305347137579264238826100264531358429668645458215031836366293623482093351981573168451955300166453583624305694427515141758716879398674026911848326272077757866034591612877538095982164039457679962227753290785810390778902158532339243705650452151096037106747845784260016613057392583929723105606061821608259451704190950999298777523186240172517037449633267205799003187418523519367099592046945532056313301451162670793736074406737313378925813378267759061636675548074790444773541105782629692421144609630466600294554009229002890102106437674785930410643924107920670928959731574479420202124423177904015355734383350929728083194133880654503979597354664964875256903780585242053522880777926364890375255237437634414244930038948042573872478183959361500794692015659786697766619937545142095304214163625119691959369504488663258420293782581449480864988228610880270613060513421716961386247781398262696222562931646586712689920043536642263381186735084463363061718105030343711813994458224318439867947865373934783574307205459646691013959188362988454096894645463269786028225340012665472745213886262408655938084569883244232612159180143641427671874648398824885404197831164994001352457818147852765263012067059676554256238277282162103451386659857720715806223316764574996829679447194019477131215334938589939195589116744194562263069333880900340274941400377623418214881669653016823350536256424946860845189107020992832380859859260)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [13070103765463135331502226614322835946057890073998031691781,26611719851690145459447255248674822,20990968338959807263404916146727248312949520096844495309951596963165828207899815387613378940547639924590332363459949324509191,26611551472500956498200073198608394,30994037522091017821628415673835531,233962301564917945434038917296322027533,244591987919674398055284683396248674319,244591987919657471765212051955220914192,34239074626770975269766216101765137,29856964820279139865489271227326482,233962301555033768375591555938642796563,26611640619901001400292555427684373,11240582930856155769155516000505886347685830684,36348464991490261164546344451317844,568964071288992016603691854502711541132480971806712168995684362011987874044800310720821953352078825988601,13618449380127698748917250017410493819403769427053959183209905679177215342687980685656671251603967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1692231062985217725179728103678057513013955104913177452029377186727478381873292843702144911634393485744397480554950606342567740316713642587829914078660443596232856966910132393637536642558708664919812790744756546886642430136014268908217614926013405367409948822670483662012260113844283637718397172037080147839617723661867912183731040542783703296243718842258486010840906745088593401772180300157184128140957166729161928913833173559734584107901112363275060210175041128887581895742831377566967483181697268879463280613950919821846541720450939635114194663133457046952739732330668365084757866582810970762230987339543042157459037578188848758448201076187906397123520463850071393859905238500227986826124018598685424838536968918997756504829341045345777371591456086397433244812796247016423279290724103802068658453857781981378956036024938779386501447890859842775930872166236161512385445394755074048865386186490332498870848984262774294478804201147869119952680197787500023512961652839126478071122451304712003879228176183289754115661467838595094090345492655721925088969745226933108267681943661401404552639511636153328165368552127412160803605089910843111209754927036653670916015412339920076111931044491591915338153652558821458534774248729515084643061623769635516845105707836866003856031097072147012472697561224045845202127568810623840712208670012868365131026723272696854872846476676877632769318902869253103302545960959340458232324135657749361197940523566007496659169132387662101785019336438357452279156282181106938318443496326222552138028331230943845907340625978940494937828625528908167436066735962663956523211666192938835421845127907065601563133183027001546525843948397360261158034008207064940918891697832012572052183073894734091106201906370172709453711425647433279374006285174290939348882047910259752974151561439774397248490058290116425475460391938721105615363908187652654164517489648640696549340287986471511671071904431032580717274356686441619993248053984344851088461359288838612358906814418032314362802883334554767227310743110019680818258175319521939597466868880654256106909287561352979846673650047032864168297242091502332666069651086120534070127054006585062250360587798880899246560900415598210943806452682508618633387826938512407645772802617891613374139122828986063021472940736207849367157206733157068780179333854640708486326657171974669844199549614210230520021526667521144016818849936629863206089567603714781952948829142771894912570176185379483840851337014433351178723365029228761137051650993688576837662517385658176032383831035310123505111396316270359583282217984942690205969353333251202796696438327070701198134638509391808355519017532198979617214886487638917335926008507407969281806620580422660067045876901993406020746269864985500162741083023203110237856613631974794976277404275087500792391157222285855663635254959671804)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69453621983519533276817853332850529923398556128749044066856001222166488332780543572841657985149280814,29856964820278106415418404123222575,40641473009621571032888588079564367647874733614913221836709971304481137205,303081509101033622453144798920202887741,2430953611362396511362986670682583159193576028837797529155672148739315208894390848,22068687892321207279888501615796802,904032306555553959090758237076506007704358698726203972,1922029796976808777469407530100312333361737,1486422505706690100470352123051400514085451,1104537541719606767883174048556956258418388206920770124,274540458768990787813248125845727506189480711999945716774518759211919328023974401624089175,311059878991221209757702777257673237179,180786690887019920381739585985157636801,665273642015318793410642965692711424497053066480159822299493624227851078811189320322212329790279902143264,25962682735907564281258820534018849,233962301564946960096503596969291162402,253903155380969617994779981200800326435,59661817271824504997780858079933867641727058725086868327736112,197398795817199367060891443150150804305,1742360707161502850043958649145729409917910,9101267781890619076865150383956832516261515710919560987818091632862084020286190945568442274809996731708711930,108524258173145936690755849705928229829423151555579,106065194091255706351641657814949649454603148858959932841862143]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 39435288648026308891784767998711673856837502163986389571931272874051479897119860073833933432589074052970083086563057051108597229385130004285515273826142272978062404671983816391176446195057944260310457364758204552021790467202500596630573448406707893682641191073282161241300352555131208321136209124637401979617358167024139262088319929985613106919377899833932978979595774672241197786866382565874807991815298707539082936306661540545498956824730572056211673214502055596734071542682971519762873127401216548208624544811527108322897860104348086599350860701505927249821537139457932254757156382016171067269093331901423417989725740021463988812852392557213059068451289734197239507124607478614658473691208539178657118600895334883762468308565546948076045542324307618717975517388464554092252711142531639442837005065397275513079001386117661812009827365142527140726834628935657163640091790599995900069674838464254344752221527521870958365787773725340408145019887414228269051065105962134925732388402149924339195529525154188410736273027751500418888980448044363338702536573538250711002594655956323235369550496874755135071380694305166758393131130840288001853298108251228125995825678828384640555747169527271466368298648680888041577787968233395448784154684624934012858255199892078682136597836011588966785484994318779920884703260987427397839838248875590932172214085400487114539991062679751531262361298329576191662961764103097768969009688713870568198319466150794905976353558962225009877311022500546010304563818050597490391673690444176223305871222571793119938289139599133915312976550424525396335776360114670999001683498529348763846516239939136542496332004366985397333000896381776837903556707929285944819224326038358950699373565784921667107700359165860727449671179908649910158733333584351955707723174071460062402194742598192484479161154002724243918597455389308784697205730900681428287821102503513895336378746538991768695435893796077204486964422443005750256286084017432193297351348250194262539329162531683743919079399437963655650075781482751688306539452341762226566070803017464288982245571298047239023309428423434588353251914258527742095870692407491765072818973908353869166980078484729417603805006520211118260463055503130086088474308143552579672029072078325725392266546818741833329390365168974116326358546685108340217881771753674151470217942119082911675753240681098265294229165377317844758900373436657652035907577733295961656336505318630768810065713269435147602784172069702137487466567031873310688308542116344425117787981834340618391635443836613106747058151632557260683007881949309063073420572590267957865172450311842985737696228882131003882464362023408368953620538509209564914864977953140357030456556917390085761776770858419726720873535342164491966613550195821832189326952582875230958850523223022038150976892425652635229144469991798038883729373238837631536754438650434676065020)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [610769278558225062052054149495548993920804748034213413411372050923649573394350021224274475406860433909659791458935937,186099059659935638877296115249930478781,4716002118273135931316213534113057643963157891684389415435931530263703427912391866703240140421288957445252286,29856974733472189105285956805895502,312791155337426094369292913219299373030928517685310469574417895096390870997530218479182357517084952315614023999661392,312791155337426094369292913219299373030928517685310469572609967190962253184281888193089657848993816058756146602812753,312791155337426094369292913219299373030928517685310469571605581810579506448682825543681999567357500775846495501002066,312791155337426094369292913219299373030928517685310469572609967190962253184281888193089657851412996025690500064453971,38182514079275646285314076320715255496939516319007625680250240135615509421909409936391981920961789131713457268052,312791155337426094369292913219299373030928517685310469572609967190962253005854146539195190713453234971073277369361749,312791155337426094369292913219299373030928517685310469571605581810579506582509076135901222527368708866329111582319958,38182514079275646285314076320715255496939516319007625680470919493500197417513011908301624025551248336049546569048,204451227295550740930577362329384443661459501061059977711494737476914309289980160362770931255029342403902507633306552902944400729,3046560694210987402954360281368858272753052429274618293516259453846727450042667394317071450088171864746625841636808172890,2743953286622677802603783413166419415848343333398735292852148176291629062108471832661228186012894117220412163001147303259,312791155337426094369292913219299373030928517685310469572609967190962253139680397796028411565922379513459423590851932,312791155337426094369292913219299373030928517685310469572609967190962253942507224943130844663626088968029695350252893,312791155337426094369292913219299373030928517685310469572609967190962253585717082496579806030549326715850760898323806,4660951425692827915687753457118561462028749550660110556671171891554627612320152078967112853426922030165501279,312791155337426094369292913219299373030928517685310469571605581810579506448682825543681999556476873251409652770514272,38182514079275646285314076320715255496939516319007625680250240135615509514468872762825900426650328460756768630114,38182514079275646285314076320715255496939516319007625680250240135615509514468208148828007968418728652047275631971,38182514079275646285314076320715255496939516319007625680250240135615509421909409936391968622482625465612377367908,249133487632303714508400791042174032414710993547481008552307527526288059453467274231137442294247525952939364638720861151143503205,4660951425692827915687753457118561462028749550660110556656205383100892871753412806105796554743076235182712166,38182514079275646285314076320715255496939516319007625680470919493500197412068494199865505566565175955757023208807,216637298318512673881122538329899073638826276142322872374712762033377470697579317759950396723352178404847890453019196420834567528,3046560694210987402954360281368858272753052429274618293516259453846712483534213561570529765984692884548237526308206257513,204451227295550740930577362329384443661459501061059977711494737476913304904599779808198606988005839040585232354264075266903090538,44045416305794837099736430645228463029031331368912114298206464806008514203900982806919191675447884199937665979276981023384939,2085264245789765067006073907163779012796295452346977487263230938663851154022471400331508690867545762835029901151050489080995331024236,312791155337426094369292913219299373030928517685310469572609967190962253184281888193089657838113188534319303872324973,4660951425692827915687753457118561462028749550660110556656205383279315178194762715084981990579341980986353006,160033171207919969871879838307674155634130678404246335443872416099175122996279960037881785345125107044494663742436610748290309364802704745839,204451227295550740930577362329384443661459501061059977711494737467040277560672539901157859418309044312072652052745006583958840688,394058244478024067769075715077756853306294332331441857419719639527265341242908407430250060790397473569714848298804593,216635810912292603106440688180067812094771664424153370898328422049089733241929165035233472839053538264789668720166629251355878770,17082484701509755428913757447485677672827252345626937081029418787178382010597673804720590205320484994617537599880347344542635842166957427,312791155337426094369292913219299373030928517685310469572409099935429879399839142931547012523678540684533297498400116,38182514079275646285314076320715255496939516319007625680225720206961655200175676546256471511271843710020826015093,360820050377071305521040839845711569133824666574128040330907292287659852909519554460930911901882336755795468962202084599683720566,38182514079275646285314076320715255496939516319007625680176680349653946756708209522517300032002725753899955889527,312791155337426094369292913219299373030928517685310469571605581810582794961193070667467180818242320503123337430541688,1508504272357902778128434355893379481150471515229080654151803522569373442315813901046652059215635118615712468894495444437191274636665,249129521296490973016807079550325835788472023119383222864991819633515609549697728329917050129782569272400905545094332337314964858,2896563935180319389331789792725976390641020,127962311763082187487719958085988815716061554726816123798787577539079768523388014128063706524945589629,65887427067244162361454135630042309879571040187852302261003650,568963797081644042624953122211550953570839347775318125395525719573914747818754859740519756108600539456899,126321673470709813757352651238838875622046013337395865835062891810181946147313996816066294159333500292,82372746414469571796455551244234894236262575082699991659731074091343205758909168524661585809277774421419104511365,536890516939954054914922325128886504669489621766224872052910990205920788287577812485357119003474620243487483387553158,568963797548944186579151731407322655837642115129343865058928086932382309758693022859403548168562229224839,30505942512518736718875538816247183,175077207565319061017667168201499147477086567171481826736674632685447927165666871562315152,980516218044207988565208049041,236968727547448260767086522288694781277651896773849593785499100564,1595404420911704179633527630281171876694242875129570710,223313494034093365170142640272627009008142093515269626992018596631380215804718320648824221,3803079213181761403829844011058279754928886724988846499286600110803053857613781543023628984545263825908767660842357466539,38182514079275646285314076320715255496939516319007625680470919493500197510072474734735544947467951284075936982445,2867244431883798015738652803456702967634273138959905740495661086980997142886872446203731929192801159398679232495470143720701890242047]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9413675066063497271099996472138733882926193563553918171584389579682272753403232052102354436242012962703459105472905891031785081294189038373132071596176611506178521104916191564134479980036071829318658905842722760133255410213776056980663393438772864063027079439438830829852094377860225838458894663586648049422935520177141306658334853425186784216969302622109904891467611229076659114826749716415334476790855334127350011473450250086473703692844361866444741727503588021239730319585460506549634978298546585800643132343162183731748315662628526061914593403540739192919589678661009816805834589369453127063262307408196792905048743261161341140790565554727465944419093945389808847697919205257500763678442813355250389654697932064660319875430153223111244663346001905943262018315305496201195284987461350667842704789375785026024252497699561954179319693639807762433973330604453638111584359395248763091800048275223821569717712256165134857570524539807020578853366786410616213750429022784140455235305232077004938621970447521979845748982423951457436398012238838601151689290140501967862430537662216446878342646462653979928552754409035644156528202248456230440694560279503628791115295467377588829961178695974937627710921466585276486641458938894822792295305743353481638687706587456445018712505395524693415060932478340683749072271894347179099974613775326667823599966724948455564317061738408012736663005193645182488522752777579986225050802163194261693912678943033520579270043993741572434457345332444264470088110069854469898415630538432140758130438061175349247663822954768866664458708121809530094014179608170722414713139317391353826490067007904197996720707415699673396750743530003361844632031412460530573318495796974853778782121703892675414422994461487211591310415665164719595938887340147947339112933473017304053673757550976789889596450450846117866770106279998230208708824304861021824497497179034133525207710934621438620065133881665493329835457935953625764330973203394742331049223525982935809380884362346216460141500079965215190735964998496487030995794538813171128166619585330050141356140621012400462016883591703390916133233262750214841979428313353491221444347474461103921424758257461400021022047399119782451925341647159093729950473517732778516248391257191501534013065970350326444409741109662785946312536768859210968121142690460053757850861589136613919628178071096649986882596876039084112100662901317137240217398621583818557561848420389023668815782119278467889950577526555874572402402656836999340228603335669825909063471806436877271981542698018042652511634924000265331957734334468652349519273426177516310789537592755582586479218178267684170430153272666887559471101026518531254700025789614488774454691164712921362971535256195657909076846652425057476720368578905357923936671580387559217747401656647605098163519654582861868433945756994451795954195357902083776463917421214793080582303340990132220629891394584524796119517251046530235847433830012116754714665289686734721870656701538687873579375580858603085386688144008795657720538331289010191094527983579461860)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69453588551685089675232205495119891748684176952049767221510255781829433528674651856959636103231547046,38182514079275647854125134156944869420705239530144927570055638616947881273215083741750063258223649423194274768551,957872928384390735716709057869912977258569502535296857,2052652361585487163422632448300564747495285,8238815992433418513738745383642029709488481747434099110742359798369054254944860438692705966331974386972731298,8238815992433418513738745383642029709488481747434099110742359798369054254944860438692705966349988785482213375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 529428279413074311963363920513906771617872722561787047627389659641406735335961820391584694745701930306955335328721081277793512401134942108195350935357462080007157577029280125556784982593582354068963645412859637101694237771494577567962975808559039613614119197557016130847138205755093085901794159737168212365065049425958524922256575138759542130244175305962293246022547061333126265734081716407439833594432555053271844303073644827177938014259500670605649363080026232836497369217241326648855891998229135367443263614243510463939310025533651348222317125466760111022615901414947885434507131117227510334405082703711082914460300092261895381209641147122379683557764936425838942419066246649845577965542611542839202649978741130887054286525585294596479042295783630216380244496652517800856049547086086839962787814896015952855051874727688724584311450523811822087587521244703859101500056969883231701416752224515615557142148308319248487033543781248255573002865854872411594868779209259833126853297173302307358255133960640489148626854096562726699005600165962646808058540749289881017145805362051677314973733794339893577672798791950155699843048416389551325549797038979703278556934897642761184851575338908777844296121733001763234291109935507484327374116306266521052451039734607226160273273661722558280372851633671794331858079283655103305977560071035172765753317081711029256210012574227546032556391646586316814446477118133847434605886530039849184778372071788611880870717577068585002566168881847590022561129907768237087625917455391923251228908325153357318527779266440435015015990727568189444832967168421874043042171689863760599143188713641140596027774052030080483195411813591289943153932893175920695906212010994623725477039017903455473601467420252909080971311704710886412818271318450645048963503511518431514136598945125071971231768926232559613804428263408015393210484773726308970119682851678628020524768736165660984769957111256931812510182370256271581198506302555944971857140646570304406764180368240111523988680906119923717523045514142389865409274697395029706247667891778114230278592860888886562711820392839251270480619931928728674866115632401994500998189614404197495896224683892495986431882422416299759221250896173976352307383036484429394626410107673639572027751041104740423300684015983936183011662581334135169311555585949709404770922798113579406123088295387846693208143228218518932283996174978652974278409696772468640561310714426469532952832136624360861567718529440456155412231197048564920619534868526207678486275496232704824527989542648432027710429995413256109731806260907312509603391686735657783544089056182002508239000164763470623302653555655667914384805291373993750986372716264021383164523716630403267292614363379615049904962930727400381096490936987336480669471634168487529)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1005714842826345033415374192339114954771543182059826551604291967574347443230573784020105708767564183742464,5159972247440951675315934111745,194765120027573572372335993417909707423896463058951,38182514079275646285314076320715255496939516319007625680250240135615509421909409936391968621449589774290845280265,8238815992433518654454201327215342416809328800069090901564266903483072193992723591216134102985144120423589904,8238815989699521993994744481643473190990461641846553922225922851569217635877683655895135383936879405530458133,568963797081644056551460743354746230724731892316419287388279747028939940792685072056289850673438960756764,670519418852818419599936884269294086066524119430703136,312791155337426094369292913219299373030928517685310469572609967190962253184298224405157854454190143287387832390363327,38182514079275646285314076320715255496939516319007625680250240135615509421911404346332745905052507725510941452480,4660951425692827915687753457118561462028749550660110556671171891554692962486148253904840218575552449261709506,8238815992433418513738745383642029709488481747434099110742354683024022614668851002952171134363871795940010347,8238815992433418513738745383642029709488508713963387116959493642921350014481915166593436061275819457789405625,8238815992433418513738745383642029709488481747434099110742356875365779593139024031323040533765935075107645928,1673841547087669809347220790713361968473316231061829660183676566438398854049156575448716171805131328219601414131144084839944717975924491574946303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 300515739819889650452576688691285905221586981531481753103972361284399461695333533113393814139514571307741206672416474532609446287836225818379013610648000822098724926351982130958390219617915481324134580858441423880098867662550317556626371044978161286307839123008212876579360381290873896946732945524796742473465857981111263907876606362810230788467015349692690814608090272858614166200853336957767283200127650004307209826692752093055062710224629583229374947809227923549624243894265936041656139585224538608155045754628269632635745826833650389408996414091209116533566288283566064279842699033439885014430365021727497565567550658480919152218675238839134649015725527532380032281338411404320255883943540471397423611296824229161640382189414982590638603359876326734565815062775144459181377513801356959943807758500814259644699531494860290998474648902757736683347394324130299692391834085093209562219939140778362816525044134406958044423237283943858053006121421255705767467227370061045177301540922420463276961575346140338222034179333366460596760979141421928679512577081707132621620769695914806886494307782180566298766187005168073956097136165836559012504591195574213237549430549376112462836561773411227135073502071844692449580705300946797455499714652178960012778398856754555090044324408852217924601692935363705059734983129811030611987482327865801850527217170120822267590531628978666356981447347099002967047133176307324140653920712029679150644335892842985873330653438221689247763565560727603058516569966322303191738113834067020000935253838976655741392227237662495712457782835241779664984454840334994726766046554280433734166469859693926144255358346493312518946320979480373736946240093394170940642489651430513360737265669371017676703547841980285501076900547678807828884592722240862642560125185047643555427906542454049149829516424066208996590159906597773029579678788868054376089694164622177348972826621945751535015191541421623688107730092324996162835874018276464204823185842737350628262716799535808974942713085971225873282164176711555575832441093510425726684446986129275818889986714325747593848115016622823783366518309243365621871344034289611421043134523802835155794139491452825293507506605962955896357477964507948980584055363248082554737051697170473427872629167457865770556457890933227601577265434784103830303455359201027987545196592258345369962950947449859299471085571134787460549365227816279229480175974248234799954905132348582013650923370480128010480306254492776110103844286147483912560219062376996667406172624799123660181532282918755083295184868067767732994461501606162489049411545516414172845825505715390486076234898620236573178875583961201594177710637847056345036442651096132056361936886158111432992831293504925157354430163154847682747273448107562717208117771562810682786017620082656644806935501144445966892317320978057)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [568963797081644032676727716933418147220306341633314276935571946179308212614128269914296466611633656015481,29857420399139886651762124353088210,669741501052793603087434263608826733374163,28559851265248772635984466669251284,3723877189607710745351482026709,289791419692917496797961727574533384918,26444801136754468152641685568855934093600056692401534533487356207164274077383931278715023539680099080007435021759652718291671,568958055548491487715064254766998932275152810390433995317347778767724591542585287199411155510963013724888,3479275619725248328994404160306048305324993242,22478465324012976558930193720659307854629628587202439519044797860181025264815959952396246466273865989202096659542371695962843,44045416305794837099736430645228463029031331368912114298206456578083478138369086237890269244461140845228867863328274746813148,1592405421648405368327849680818911809573156627112078045,2332246036804215900374415359562191453559487294068923375087175944219358,2085264245789765067006073907163779012796295452346977487263230938596447992126973523177141720690558083149022745374035982536934080752351,1861977216072051487834544359900135911120129275119648285597260788497567992773473412561427278560,5467049107285401552826802383585,22478465324012976558930193720659307854629628587202439519044812670726426536051259919349581363779052713413935280730180805569250,12677760970163748110652309704244770722722909933247838628579,184143587934314303970756146959641049945125917386362384540014984070602959067484989465714692669775838237221007596811744057432845043,2562385144524194567316546736580216870728718716057032489705423098246512748743923211383019313579478513961331873344292760314,312791155337426094369292913219299373030928517685310469572609967190962253942529007667479717059103581469113247365966620,2562385144524194565073247545092500463869366416878063366730592926192294255225788990056431270774629273917388491611558751005,38182514079275647453599032492265680399659427262679657857783606531136355529076879101192898609923993157310825474846,122767925149700321461837669963270868502385642341287420850133220598459337132631762346431979892651436869,117294695244824057725484550950526732663727287544649,5890273409660052545260952618243324974975419709968899786483854042359104382615184778604682033365984198380333906,395289557171692752492771227850108153970342948229899771640211431610657055518071981371232993690393194355041949370657694,48253119771935150450777723848649318194998638264065227050875732316832749466378843065908562770919793554035981790116,719027241787112118608808108107910711134070738408953353503317746767737838101280770376959474384630089624495,217312732224351057252923109180341296523628742227261715364930729410426748980830491369648648789433010629721046183768103144080387071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 364025718272288587625924395060687681196971346158153251604312912507418283434707012164441491335827268207319822075623612175670405486083100772638664452290016649170071222389308791157847768109440374292663939622102820537437875187335087976718345940698804647637697738512758782970685044794375479729906750679526065819667493364256086960489313803488109326814240904860731711047478678501223099056083758360394262094537175565444919076961240015174890474746119840008067795902618100906030270603992666984591886107312894184322104183645118030047163889465455914047705740195668107811880696028253575540577862188324807380101033977022178973970961884999718615914890851175685252774914934780009684981180695163382744449410178248944680998920048467293556864730351140443365289460797330493287167735877110856111062458434323903949512268184075200894076473098495966437614331000136095617404223294731486803683856322116088440191021933951319572850245676769801959839970638626465372026435009823445319103933628353411735360621328056110705789487669821682686981271619791621894883028278186479027663381369395368597291459749451543745455865919731878149946738991809872501559783109814613063531613105117045628700387726848538214494217666416531405991595717134014567988375449574102809970717700809201202901447050445159097937012011856267452715104300860532791523161063878407028204586252673575562866279935654087023439109303719966046278023249232421851995486274203424372994043372501325380076159258203091897848822939663762413146343062326375007227871838075253078593232030001792195430478029366177974293046601475473919086274207870624517926155403817973363115068308558504222628033401339410872269426942339381406374389943432892035738600312116047430637637869290519233086478626998494553611946380284658052964608970662082900863421053519603831319897510118033779573679218641126297649966638664096633792758275967253601234437363738463537401832808724346676546026948060383860535984779859367942710063985080516214535948983429023663544566605064418406929886558709447364932929190712261830732331012224468253647404279121829258505914506699763335011140533574218711562272152057947767193840038913156756882348710282069282938606932492939937876409036842965864126293212023759688740484265531123717845143555889600590141809311469419979421810316415744984502181212128767752705136673107546426396626412831246750784656892232544724012825476755295420518182192339606014324765654691701422170959323843977580465382029608922366202891752679752546909947889250872474972631237730071583889094630912371966646988363233187615634600788534434728891715221084501396871422263595748913187649224122134817540278941281757960773099506934785638650805558055304392792134228601103211702240461533459374065083238096884039089887867202833334063041209895747315534564623086960116413821925184119866817749740170548119179778294396174069076201529253464067829729147655486046866034953028685567439224601351945645055429996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30506011840789337598646878625049690,24957425206976408805002119424973686970393005500617673060485197444707163217626634733405355641409142667073666705558042291842183,30506011848043778158188784126799000,87771913553172130671877634329388926656734931446996021867320890895900089145441747574855769060282576054,82973973315663500891895814939504740071443265250327668238474995668928858655696561855585338488088418958858403294391,312791155337426099838421103559710511948263049199017118623017727316215091588408424174069797914666005650972745211686072,315254232085235109345185253064766553475774075365909213422984825212027799028238666254965149990409214642030933780311225,315254232085235109345185224542781622138100361112581899954662824610767094649549723326915611190818901476229313584016571,312791155337426099838421083187858778894172826588094087784795654281229786476653874660343912440173529526568083251113148,38483182627592176433738429735369985155829454964723108504749085924449147868621541844453228647920176620750109781181,38182514079275646952924112987060806740000863592508967967141336720336863315519852526863530201088636409505583836350,38182550829012025649015548110910633465756667271562045133508317393323277819607361553928087492941344614715184229567,38182514079275646952903741632650989059564894824860377891889141835487902358318056241442032601772009017376998796480,38182514079275646952932260136380380267654707097964342370732097358831800679547341567772113077773036490176229125313,89959164277955142596250136556506548022088100877889234303746661502310042144641123498079282237305630053,3654487257295893940274334903656,38182514079275646285314076320715255496939516319007625680470934460008651244815700497947065126154400211067509779819,568963797081644040635174509349347952681580489711328885267040514674760843176585999065447041987165735202156,4660951430614242378645868375830806515391980423483813495363944482481407544090470561560410889839948664238353773,4660951425692827915687753457118561462028749550660110556656205383279315178195006104000225810624429348001787260,38182514079275646285314076320715255496939516319007625680250240135615687936775314274994156441004380212901229735307,568963797081644032676727716933418147220306341633314276935571946195643760230586270363561166870526960971163,17363000514100379571524840166895009,38182550829012025649015548110789216659992559204629578764331847461658127392166602833849849217332663096889858698679,171958921685593581843366544125575769026147613228398355647260537205047446010477869892714986727268825874972544125673136203988315620,38182514079275646285314076320715255496939516319007625680127634498362157593480781379947317760800543673091008605680,568963797081644032676727716933418147220306341633314276935571946206532795972056301194389154308343543737842,312791155337426099837853617914855575112319585798031466554771649613373942748917926811604479964965984822280835112742398,25962752060549764262576206996090367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 297511383222470866516313015307268144823949649785850226312749608201597990717017900138608409825982015887030513748397946311669953504033209392072779888099379663722081707786794869336137264639017735957847469695500085185150292625683504676747839515824552592543648262124531502581224238826495791201865426565902633716582350277491384157615661769381851857444682402485365254655805269917109644136870250349319177826712712296648462111443282118205699949342987740906061365439112861059080931410894542488640558784214406120514803927540531596493735250920650066643101260329822857677422545370039268375321684390015875696130915951785580151189043090439549628550562623805203485811952270332028322205804646218654244530041594894413371725599307842276461976031870575844218673430317368072909707239169335864755191892219718825196902646409413277746794311743522424581446428670291410417311860285107327476444073627804409328218774631302079182674097619301109980004447166573131372693690436003719182527332762702324622493469113581256983608697004335762118954186663238330527114820705053147729945656616098870493245189138402480161153265009670732925030036513477592144645325355258850663212451046982963859274208970138488845135336241977019965996409909757794875496420100576229448048833890771975949139763880465002147737699769006801396440772800532149431038744965673198102124347193859993913942684141133155433852799275032759499110286005434876100343430624043352544932316052629584548998655258022511176811925602792398569678382236038819955316393752738809792254055345399155431177997792104067247799813834034142441299046490903011412868232165750464125182511299719116553385019432660500849401152267117733181550473119589663066986211257628317886931464371387904872110798390544060632686318117445978177959640350559419810372212041713812314768765483827243199396116941484877563375327357048316572186827533797661656892615835592667568102744501911536147708431877247794567863177201666868286609205964414018049468517158957757580709623239980952378893408236561051459188623624875757180597394602836553964005516270103168117579227518116575797736371348933652963705804003968732467934985891642930294251521408934526205558182021210538035375318096881811059055523464931138970207216868920665315462324807053794699992999813657550941679282326253367087901746869777248196772072820932426322826263836276928535340269055419278515669385514531347927744918928508110647678743657505080394447188136572084356314477496228628948582184636338490896806197649363000292646383653081281143035261505209624133900994552881954718980286502151482980428007474377733986090268704920327275203002349941011111890066872640740986162399605220441445290320108359490841073273942335894805496999453417189775201776435881388350488272195946644176701168416667868113467496293209173723075778128568009149486008984730466952422855735090715511672290968104578689006492239915093402987300904162594149427629550727356970137488335783115986395579427913764019896987834882727857925413)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20991059107636742175827972851580388615417214439768481447315689443847837685041115756021389890682076189913108339359179681672807,2562385144524194565073247545092500463869373830285762101404395183657047552019044212676673081451955730628841525110072520296,312791155337426094369292913219299373030929422642304944019091208942510687502335622028499384828611043378216117674815081,575683852328279959778559250088965594500026127016833803730817364183486518574019707715538688794205194661482,4660951430614309140468427317878305530494681557173278825430183507534856717849402805798954087904294986034818667,4660951430614776387632535016958829441492906146698348167044449025328282633201113916363968603024612508991336044,2562385144524194565073247545092500463869366416878063366738820851228398704719956668232418240828176890852451463195399401069,568963797081644056549032310897731946847508374191590416565496281719186509312570074995731538608023125732975,575683852328206624991259374151853841888697945408808725669779212445259327116333661895855695358444477460080,5124467356060794505786752420188034746485855503703818560815903363559921722021946635734156324053816537935207646939106618993,69453588510942877875291239999554344502586250327325268816863070124057502954060657361498069816123174514,69453588576129521391246038530341240009596714884667387945501490789463118920927227454119676577432317555,38182514079275646285314076320715255496939516319007625680127634498362157593482775627589187207643307862626454842996,38182514079275646285314076320715255496939516319007625680127634498362157615258852944017017836325294452767778254453,20991059103942201877080043889397763800017849687065095100499684750976029804485882737852760764485230331021035276283199023591030,5366550819054694338973076322231978350714450779240915423070788594122434100619450570606962624445962833911655761450903907959,661253098997324129927342955756855734421991314148817284522187426324496880055651774183992475650449709426753769933221496,651402597448225510124273195731819830970721379331200922855200352973435449612777471531138909086728480516552112935644793,646477346673676200222738315719301879245086411922392742021706816297904734391340320204712125804867866061451284436856442,656327848222774820025808075744337782696356346740009103688693889648966164834214622857565692368589094971652941434433147,641552095899126890321203435706783927519451444513584561188213279622374019169903168878285342523007251606350455938068093,2562385144524194565073247545092500463869366416878063366735530043030078619252746673716412482535331812188505856193148857982,2743953286622677802603783413166419415848343334303692287326594657533380610177012965642125161811898712787185127023878188671,79967838809709166571096723112940465669549268174781135068398508184674965734000501914213234898349714151709717147265,2562385144524194565073247545092500463869366416878063366735530043030078619252746673716412482535331812188505856193148857986,2562385144524194565073247545092500463869366416878063366755277302995032065947536202829277473656975341011388709425379389059,69453588510942875932622347773825273583124343503806362174456231071917981702248247622593784610914676356,4660951425692827915687753457118561462028749550660110556656205383100849314945832928090014716045611080005824133,4660951425692827915687753457118561462028749550660110556656205383100849314945832928090014716045611080005824134,312791155337426094369292913219299373030928517685310469572609967190966273339749512353338917263373306527839347871428231,2562385144524194565073247545092500463869366416878063366738820851228389725253896907164888797388564682009578697145855356552,80118145535006691897681649871134983239301311857911267540123765826289815043239089704292687056712536007282658487945,2562385144524194565073247545092500463869366416878063366738820851228398706547012137193182587766638837545323291971852283530,2562385144524194565073247545092500463869366416878063366738820851228398704354581258898363283281470766800476901221135920779,5366550819054694338973076322231978350714450779240915423070789598458705775812201550292565343944961912981758945429660216972,38182514079275646285314076320715255496939516319007625680127634498362157609816993853821841309796034081302834687629,5366550819054694338973076322231978350714450779240915423070788594294094554014653717232784318614401699468465840412369727119,79516918633816590591341942838356912960293137125390737653222699337577569532809749942765980113126035219306483134096,38182514079275646285314076320715255496939516319007625680127634498362157593480781379947317760800543673091008605841,4660951425692827915687753457118561462028749550660110556656205383100849312951422987317567406683923132629233298,4660951429520617016244416070333165433098129028310661539585260806403002727295404860661135346969459233541697171,4660951425692827915687753457118561462028749550660110556656205383591541946522294674897418951186852669405900436,69453588543536945769894261150046108995046664307843893646846510779284871731257126657906289278497959573,38674336559376622502740385776317933680977639249515604395759150778490650397068383163328268250055814433871497614155936025390742,171958756179494517777039719541946481049746224636437259061305485346241794758044516496182192824576807857099624530452044998967930520,5376637732640971325651419756497615115848551192494154577417781348389711206530257242208275126362610044260067833429427859097,44045416305794837099736430645228463029031331368912114298206456578083478096461622601422410738462614758831964932661071591878298,38182514079275646285314076320715255496939626787390740236705469841615074157995301238327673468872903479260732305051,31072192918286208345305092725085331372398889465738095369745232198748300577830425158322981017344176546563710108254774793186973,312791155337426105307115340036592502858807447883527049096137776451004566735263241562481951837369111906404461155823262,38182514079275646285314076320715255496939626787390740236705469841615074157998624308317135758555162996911433166495,656327848222774820025808075744337782696356346740009103688693889648966164834225514552331160490283495727267477159259808,5366550819054694338973076322231978350714450779240915423070789196724200697375339221195012951518266443717692454738713489057,2562385144524194565073247545092500463869366416878063366735529842113720365270576460158188575546829183178783387589927874212,38182514079275646285314076320715255496939516319007625680127634498362157609814335073282002421649206525604887899813,360143129065030090955714078570286011589040380239503252230394259720911549439875171911523440835778302295428419374322125343761215142,171958756179494517777039719541946481049746224636437259061305485339657968184003509088694396941326107249882653967257813774195863207,171958756179494517777039719541946481049746224636437259061305485346239986511368047872731160606489800176685881045205301633117957800,11539956782058857182244940861338628692046030010660267029921124040800587386886656624229512367580308990049104932860408362275067715534302891,38182514079275646285314076320715255496939626787390740236705484808123527936301316107398241548317161648568395738796,101234008057091549402862141429485628830701019041025648091853072903593317347357299080582650939347264828354133332944498600792318776429072461486,171958756179494517777039719541946481049746224636437259061636809625619693968740358152887099858365957779031981866469590241483271855,2562385144524194565073247545092500463869366416878063366737175346671077498677935519856599528260766989347790640816381341360,5376637732640971325651419756497615115848551192494154577417780344004330823783700059995585172340763546569519450648236633779,20991059103942201877080043889397763800017849687065095100257017251769278769088872621048178451945960865779741783226220466515636,171958756179494517777039719541946481049746224636437259061305485351178308430008134622557875608730631435610700545219955499609468597,2562385144524194565073247545092500463869366416878063366738820851228398704720090489039156878765749725213424220679461514934,2562385144524194565073247545092500463869366416878063366738820851228395711564737235349980397619212322265799965329881935543,4660951425692827915687753457118561462028749550660110556656205383100849318268902917552304398305128730706685624,568963797081644032676727716933418147220306341633314276935571946179302894647410313259346574127139502796473,2743953286622677802603783413166419415848343333398735292852149984219534489264069814364423029903096869995772906432758918842,312791155337426094369292913219299373030929422642304944019091208942510687502319285816106669658874628862662116219399867,11539956782058857182244940861338628692045996623640117462877917477450559740232491828643303011492375121250752438645779470113537988357107388,312791155337426094369292913219299373030929422642304944019091208942510687502302952262494464612627944159647622316011198,6770976878199772746307820010648694067378680154366399191550297825816375638424766527063739208928435449022754495,4660951429520617016244415948916359668990062095844292363115329141252575286536684782422859738287941408216166080,312791155337426094369292913219299373030928517685310469572609967190962253184281888193089657838112155498616986418654913,171958756179494517777039719541946481049746224636437259062962025808980600505670492883979667082271737277031363192772821890755571394,454392566466253114062877995231101761945322682978873689515459229237201979375087282337605493296589151434335505218645704,20991059103942201877080043889397763800017849687065095100324420413263042204033123427886551758984305357171288407840011415826121,4660951425692827915687753457118561462028749550660110556656205383100849315610446925982472504923562020469583563,4660951425692827915687753457118561462028749550660110556698112116700274810158896731436535308398646678507335372,312791155337426094369292913219299373030928517685310469572609967190966638715158845079068468184581485598594261586128589,16458891953818143569227200574031831577370144462,1547524900670038001973731549825410442418027230427983573,15219852927043023043618736816578176221142441520592551558078103675245878596411329383088915430354660,74648409204474059125642620966683198464615914861636747248766267257440371150245492035514689998144253908,233962301564954213651421260540050714582,233962301555014425119827921705714102232,20991059103942201877080043889397763800017849687065095100324426995683226679279924304644376113443525583267742789038757994672089,42723304368214339901832600029162920949374522002983551859637158987534764674529406063611439566312813129519844789142419155300315,289791500505637215537536064767609188319,171958756179494517777039719541946481049746224636437259062962106703630544732517718650592668911719146220391929974718770020580700128,171958756179494517777039719541946481049746722141806289999501765382296228814224208464486693248607586890714002911571866677242081258,171958756179494517777039719541946481049746224636437259061305485323199307049231724343037851243890720200173715210879538424424017906,11539956782058857182244940861338628692045996623640117462877917477229676864278837322978241353031172849732049971644967835226904352125988854,2562385144524194638988378486269951608566871694247249389598078005369923474953239596873426735826387675131050953392917688319]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 164443346466230947018878740835448586739798795252814108402250040810592450052693812799106169858235058315321421613220961744831665501975683308603440488197227904922440726968288608741978802863724662358512617175706090276367803827800707462411294986678088028828411642134611269470176937521657361766151939039241878772805449909350715589454371312329890800808764619470066949655406404898447654967871655370704100818281529759948559453112616140136938104947231459666928501039014655552845722239070999640624364067257351191451491344636397686993671456486278490962728655769463004489651050570197505496375042149444271375703248380331346673675700263044704761074379888262901852436008024249722250629335063167070809411107119412297057094228585583580675135480094958986949961559215056113256056087442796283768964975217495940193353300349783180386372207980013465403932710930499556856562917901339380044599617397779152870432519964650646999367225266794476353666571757378567461919167342536002406514994631926723969362301395156208061627476492604334413493434191824719680833358447417361518060947635680367799862854001842612626868289776385447399679942352977043546354163940990527926690822697054051261368002815803871003149614008303288838937054729974675748177254779568451850746012005783500488111280922872707904201041672085383382877158117839498557908938815711603844559683175796343879245820225473059491716151229779949207395406744522227233239053610392506240632746785424783574933394889869604412651717506773417305398243037427130264670155340032126144562391954198485077396916807544024307553251882926655742422211415669158162333059762274927548708433615714414159708847266108445530799449017082362474118147354010144804127991679017945708993949107552563631904419761292955522818786150453272615027811447874181346132073569591085322931032438020326244418416571324487566503569896484170492498296165938598383074042619502350003311250037926293061131578818766852612243171312942805903970542540000865792818378475390599047140759102556716092026129064775747430368642003803865240123266641066289869883615441913057148098514409896037617148441149826392146859439286879337610507554326106655474090546795674528834011376389728511548639447507391682025502553339008769684955944620216125013656269542587388853212752804769734857838604358968560930465144729825335290852610658553628944629298613526543115401057123202878093549980235797816418780191287021442952411822398284232650243673712719839185865155006327995744389768628321332942865430420014311146131332238636285954200832814916767540871013500503751076047543550520965058230902761368010288501388038651903443054524132082824312874893531742021985624049688269034024849413061178353133934790353978924418653014477471687380465181468938886991633541684082147119472971131523365610123816757308603583535241821679381805261469635937913915701034715691897452603924133400874785437171923254641168048359810539471760271939859547704938004467750419490627965985934364213860170889789080144398558437844839428421677226321251877563564699062798877528766865712567897989021039268380276998600198191789584352778127585699977832911995827460310209259937507673572163845781738265623448408157026640180121322674461077911061347290205036820429912174796684014685843917100705949870917723399573596704149321564253237171952255319037593719490603057062118494763078998788183034640)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20991059103942201877080043889397763800017849687065095100257017251367225525893677192905232284027775933338382766971422324666375,312791155337426094369292913219299373030928517685310469571605581822559435369884236764197544709129326429582616111984648,312791155337426094369292913219299373030928517685310469571605581822559435369884236764197495180647275009844172369801225,312791155337426094369292913219299373030928517685310469571605581810578044768623196839720338427943992709484998853505034,312791155337426094369292913219299373030928517685310469571605581822560532566569783871891651798387124881814352551849996,4660951425692827915687753457118561462028749550660110556656205383279315164236246057620631632489529653246144526,312791155337426094369292913219299373030929422642304944019091208942511784119196348126973951752266886538006802833977359,204451227295550740930577362329384443661459501061059977711494737476913304904599779808020173802498687776892312897736968600771735568,371894615992552173212202182784284457123175345370436803407746515329222079389355783927176721728813344455514706241761297,312791155337426094369292913219299373030928517685310469571605581819566280953283625327038113648145330409404091718545426,312791155337426094369292913219299373030928517685310469571605581819566280953283625327038113654191287691075938305552405,312791155337426094369292913219299373030928517685310469571605581810585717830641481881084305795892998720300873890770966,11539956788151397401110647770565358475508586266985744811621804900767527533050686483980452745695634100101523969445597056556015221681008663,38182514079275646285314076320715255496939516319007625680127634498361577725100305962228755189809640850560385134616,312791155337426094369292913219299373030928517685310469574417895096390871176045070424842042950424095125786211714707481,312791155337426094369292913219299373030928517685310469571605581822559435369884236764197544709129326429582615843549210,3046560694210987402954360281368858272753052429274618293516259453576987274357156539803542185720481991101675210341456392219,20991059103942201877080043889397763800017849687065095100324420413262846017662935716392264422819379191122493906038115665031196,360820050377071305521040839845711569133824666574128040330907292287660656672840690909384422918437329507053616133319568908544487455,568963797081644049089183764749122842145217336772777680841812310090760068648809641840721448498699356450911,1408686130622419089629509382487625572759521072221694026230214535767645431936457132341699752408615374812008458261953216991240101408864,6969774847223886978300522668514064014727154210195349742933434091810942,312791155337426094369292913219299373030928517685310469574417895096390871176045084382303945785905334928226063445242009,34753566457001764643355529855486835041422904216704988592844954,233962301564917944548451073385712038052,38182514079275646285314076320715255496939516319007625680127634498362157571698057112065895695412891215322562015399,4660951425692827915687753457118561462028749550660110556656205383190112192082673484750305769680356073235656878,20991059103942201877080043889397763800017849687065095100257017251367225525893677192905232284027775933338382893074413330215151,2562385144524194565073247545092500463869366416878063366738820851228398706547012137193182587766638837545323291971852284147,38483182627596004222757498491845608628654033165791848317720049459609159474666911661906135190974082375087953129720,233962301555014424234258105368425574652,2562385144524194565073247545092500463869366416878063366737175346671068519211741937970367826974417793494248602114654843133,1219656418840022780357387347734582108729598,2562385146628745732207199422290194214053791422167934321164979493154525017721153241793228062257200986378992618353973113087,312791155594329311919781899619423894391781028008072886042386637452746544321163662363462735531664225808352500391194880,38483182627596004222757501475906473535912838917963832001993722218115625123310049428752628926681251993874719682817,2582562669242502903288258626765431997712316997430658224673750972537835056031817912706973307206343496401338428332009697538,2582562669242502918968932579265019820246865366250937464105889446968506372042470459508909149731407824666341205861397016835,2562385146628709027268997480538147202925568742022837199039580639011998739048629321599431355923572474526319110538045534469,38182514110634261729027946305826609275632222328891349731839969058636487080376223515428173022720325571829932601606,4660951425692827915687753457118561462028749550660110556656205383234713673839347110239350998942427959399657736,20991059103942201877080043889397763800017849687065095100418788454522811212818671072690315234417456303015300517843294943817994,3644641772358009209633389457676,131005322204233515099543578893669067828042706618521870363201210781172335513539473872966842056421927440935038841690439982738614811662330474779,1023778252741565634816741696450417980594796899975934237,38182514079275646285314076320715255496939516319007625680470934460008651244815700497947065124973772561553079513375,28559851264043388645290593988686136,29856964829951874696118778789933372,568963797081644046105244346290402989212923847891852640239075405306672434453511441907464835833282802331981,4660951425692828103116449271860038910601667085737125949677909551489357516585884849535016065415067760236540238,233962301564917944548577176365174403408,38182514079275646285314076320715255496939516319007625680250240135615509421909410179820514872816425231763963490641,131005322204239607639762386721816947234969211820846882307870155179411452198934348161527506120059536079278512490890537602113396602581438017930,69453588510942875507663527599447039319492051386161601346429735029262461428414282992208472222275318166,38182514079275646285314076320715255502367712254214582844247156632178887601696980385809465520703724766243724571038,2950375097948933611210197431247844959490971739902432893094527261096525668978487525445685072572051165152397459021414265423213539471778,38483182627596004222757494513745414216192172943409757054031370606724965242764281422491667249274338371883438813603,67092777746946168432539546012908053416059460785595428710232484,43717541183370449145234197668475232435526962605593537953305267451654303497829521508079260983632607880118443485583031679431077,53062934981452133112394833396121820683933448894487422629575773834238945626902975116891067504432323375718551630249,4720988349533279114104050897912390165726662183592507814068503213366850498200531156958931498210663787203957674555429990826,312791155337426099564714328661891320688257129396541233501464166951048218968920090389082800297154429102526205184291253,312791155337426099564447277316979084565756807408328795885625127451764030705259017204100107964392056290370469522158018,38182514079275646919488193031857798408905860279337011216506991525552569463135838704454121127765373325755193340366,994725683092959954416125762239037993315837028184454454140396988301488297129855901343203064853071972509614055488185639032991958465678020254103591317775365924198061329856375098650411402674678379007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 23090286609855789401354406027532381333171424837217332810023046915651807652320421473785940868497250507415811786017319219683363338571606451552553297112030078527706382915774981024859686626393994350773719663284842730653314654980023948272261924503604346526218833991422921293036591051658813861826199507471739062662273395309606459864370970176840904856560916628858827580126150678665570717922852713461552791346749257296934083419616576819389192616436754980798730549106758001807380753129443892669275543342585397149848929009459794119163665591389837194440279649524895248702303265451872626152124644386490588448225889853152764957670528037495055603020359293719759073932690117792832696766991416236231640649867702898966359012501501613577628716013789719299455397127134960309314070525477274615523980572474809991299743338084833808609549899213059077998585843308771384133643865266251360382881177792769201414923864429937906829281308756632111949404769901759118591472085243108857757895798323540980763389282574510737633466550586090434492972820392397171296427510615474792513987506140826200492266679957314794795848761620752767216899761060234833478190483778119813255992050966878707971862087552231818214454737957901209453158567311897486491125815330307216006851199280317729752691348107794399098624831543001491911316215696863688711810241174005964966574367891408815339887586632537614691318655150921328011270315926209538361504011803026939847805540430625041906850425394652658893793757706926812852598085360168063617105120178158961112189843641761124461160687862756909281630404603053939927577340946684894376254286812211015478294729193732199603076849336648130119231609418548140637004934884294346805659254176294070725285216573574070256349841821213324105645982958283475723473823147009311272687516372113343067009063592631988175417717682536711532405372050666930821216415686998281613279532790653501566052606454665960726767003106113935292800944685537034825824829453348795855576012254351284493763562654262764752247455800526013698930186742176260911043166569439267837840611814058856278395765483381663104373036971016536765262109210975486941641810381175123423407303129443803177650114526041619804558062459177838187083075020548268748713401819721318535150033806523293745818669046973946721631382618041751693380363662587995440717239541264163270900608302253617048502669200013147292163387680686409637300608419701018290303891694578789825374778926401112146709188517466616805646004520031372381071731735126800651543811023982831156997732615390206647732737566660567436913747627354762200318107236238383361723604214717160236018896341691867845826848505248908672428833590358075163590660421744871263594055463139600949588616542117446549583960863144933698703282828953072423793554520349664415586590090565922815060941321933335597589368687928500768970526681822038343516262560022350261222329171331483741235763316387329902147799044334770879590013537106264931758528012251679293919163874737689762284912210421858937487431048011407699598276338835805530532047594091421543715797805685441746034309240928164145617851586564327293792312869636108545249173833076)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20991059103942202739560961784886296590999778899569844832906968664430388391211134390774831040291985431259262745429035140100668,38483182627596004222757494513745414216192172943409757054031370606724965242764281422491667249274338371883438813869,568963797548903444364559107565711009840817784753860725725902813486438815744965809677842546965590313120447,8190036346062764701237737550403815114707774720258171056833,10055266896297555150938494907858855414712773130962063203278136722122095166583611409578230688492897697959883458,2562385144524194607631952095780692660762679766289029495895044659818095070173616679214178990901650222935182110817335227077,568963797548903444365773371966893685420273954403425031448876484189994674467101311281995226870545888948935,4720988349533279114104050897798309685546300795213863918899077550499417585104659665305221605856970812472016561184549483266,568963797081644032676727716933418147220306341633314276935571946179308212857517185158116511699000671449861,20991059121181031444044677134465645336582248312628908744672756425221991736214782116199492246402299173256288874114599606137622,2955837852688968134828366560016069174344291668575256906390794194960995294520386226400245277173755112971074106594523066728580573672215,139938896981203083915909634253785570301321598176335189448155693987174266097555865065434727120723763958765891302753278942506161249590024712993,20991059121181031443997633197996264265622329748555944459294475670469066803701599613129490003091156441286838518129332290958196,20991059121181031443997633197996264265622329748555944459294475670468919678136423559295073112218091821454798454569366391468972,171958756179494523940202632703497900135786443013794587719198746397605873422678437568702819224766993343535305894629548041475044294,171958756179494524090876393942113767121421567075497441173275748933054456224617268181843914676722682338263962524065573407337591772,637148463595679356392991626783813120298286619418084206027600493706601918217157137412569296354814200872941791227475111864125940307826630713140921302455915737426244570466895970076881490504711490535760534287359]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3744644528847712207834977708645086308318125655458623384624689523047370432049604308545573372809027381378174065065112338006584144753712836091393789567431598568823241381317369116794237752039822633852600522517991999187088308395447680505992766769909680933912141012559725724864901397621559715221608451916016887439731648657928774282533837850000351779381487588507672931338683910037754485724237316787969641052913320167362609915859012870750519630863723302639794851831369989351231670540263371550249997787735091736455609051280082774297344827292317743522570043296976014476498216818391653742614972718164716157447844337450929917149962322125610319111662052066839560344033169407027699247560153206158533961530697978633157357478628724211784110860140610032019102112370924763211881193659042484680584427945770658837081443216875510797203303731881813340599610936225112933658864417059246713659405909873217771353351057148819362095719544450636785089168480912560959465175621831872468585374102518643852631667565491658403989740277462721131392395123223596721946530377365795651622920970704902044961037497000175751160051099554248837538912513726185869213446422888282355584860934963648462226550655934177412035131395169214060611441880765888261350549617197194717746727525660232758983657614841656628105761967219520146199319577567482227009439133427887804961871726128646321859704051889437032707476650283900464002400026953068027140750272552966585566586881669454680674388526664405761585019215190960790723901145277605450447723036117397209149218015170475556897659363889959198207926421740072984995971370304673528165968573650820573726743492427010650229192155606174314743313256410964534960739313533536766042568888519661325554211130613813821515156421497569979704968254554900996112062044396930307887969074017152276894451466316525569006898977983240645829712850125831310682824452117703148476157350141853696317499540085756658539763894727982738286419310474298809802453956819161229650397377331421233561128171904980686406912287589471248910356024061591752941494548353146968578781775473607659851643233667143677154913712135741380337046220823226915029332566798340986551015569660872062501165697863955640806865832776396622262786809622370211489313144514276220651651852131517568439316877024772541945089535293759186522937891841555766937293792144316028606997208236500630151060585519211574357623815847115339313134887366870248011651894968179051567801324221330673582366386713751766546344207192868890027525129096540166609080058755553301816520652140486772564227135091867047725326006673293493186713534396331144042744490697283741684310257226154122320445614507061802187220250631839764912133725303129477359399733806471029588287009504675033648610970774999277467186362203854582330091185691085267145790519245802522138499975979474704635167744180606912333818458314447521352)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588567981377485908094185267457255959202240461514370837745786918557123509702255066329752698729728,312791155337426094369292913219299373030928517685310469571605581810582794827350483862936352508988048488261268587787530,65538393181146735219106729141224044479118419427302809451549587051882636555338123563438902899800325750824802301196,3307929332865723851657823106317,2562385144524194565073247545092500463869366416878063366730592926192288272203818016711399711499565117385239662304914683151,2562385144524194565073247545092500463869366416878063366730592926192288272203818016711399711499565117385365765295920231696,2562385144524194565073247545092500463869366416878063366750340387514991603127279178232169573089974427416068215162257126673,112398250862265978701490992333139016363151750743773427630765929058269197512286642674984296086064054743823101811633957026609354517318331381012,312791155337426094369292913219299373030928517685310469572609967190963715578063364571136512985765802517054977841673493,4660951425692828094953384880183508220759506454271536612085159398841610879960043306798876226036519177329685783,4660951425692828094974273245359012005233748919077375155553241450635180685321056105501634480695281119708427546,38182514079275647954278031043566376215993246272476635804481288413877404568019138236220497421003339769206511088923,4660951425692828062360809258831730840464294553298863727764936806259123986189513944183250007772503101034050845,38182514079275647687214466402209882717269852565254253591803990651360691164176380697569381468295185159509025862943,38178544582781380784147942903877479982109523766964995745226535178583330174870300170012564460004805691047186334786264563299616,38182514079275647954294348219742197963882777987335871504435079492034645934272310140807009300842127361562663564577,33716416793447202741206829799074633475204774408298935005530611100039658479154994549915214817628904967514474779829681726272807,4599945386497735098096794706495148737659586907053719702096163520356827312667569538216194742664958132291304599352303007018,5538028350021403112510656671801247421329789265439625737138037274191081340980725205310309611424018452922445208737026258219,35419928594659025401132,33716416793447202741206829525601543282455755421661312187510141927312145101179794597633043966140335701161839359702317033174319,3044563282900834210341339626990785500323371360466018605653462765738510948058648937667424209043668341830702103997019372491871315146032,312791155337426105306347638208647541808136289625360467022482077046717710194115675025844100780586234699977776657708338,38182514079275647854076231367976555057552384215186997093843773514638979077108304933670175499951887493048804947251,35419496196319849526580,15578148459308954308956952320292153,312791155575956683610911198414096063616524785042703818724134831380123654858508609015223678309753469920359428143560005,312791155575956683610644147069183827494024463054491381108296110606990910988186228247295141572568498280476801488762192,1408686130622419145043691593677855374268152640434242647338883790258372326932716088103975347272397433100424840123115520965545893672354,568963797081644037153426090914243430416043381249077518430865270784691675281305863865189182660186745189801,94535325958626158036950555536086046245240804340859842256624452701905598609654307879411826785275972713684382111102925983245131995986647954912,11539956782058857182244940861338628692046030010660267029921133087278509301709687153218085522424643007953999158204309401506071686911473127,312791155337426099838187422935177797974038091858908516656473577834972035076678979636401057282920955004784448830027240,4660951425692827997180632159251715997502360707458852134275881945161582118852627632818906898779456428975437289,1146361581145112023618467183370214338938308621587641423363605810012462803971149059878370953953722126040766853555637391999967806492389613131380203,1146379444070015663439131723807011391908426532260537867883727462041488597822308136585386598135612916576258042253822715778873973964193041530074609,4660951425692827915687753457118561462028749550660110556698110289733910817567506336462599260854946765039842802,4660951425692827993106062761833184732620336884419622015256506714362055678837849289437778375673465897104815603,826535263452120696571325281863119493733139146900148309911107558418109221646986041404144685007270626571764,568963797081644037153426090914243430416043381249077518430864690954413518902497760058490798469948201088501,568963797081644037153426090914243430416043381249077518430864690954413518902497760059671552222452831598070,4660951425692828074587501815212628183358164420794748457315242460999505709601352802413669138002511853623817719,24896655337735342206280908632080094986714760671644138050998439659623038009306427400109802739249207915190395289780986421107932588819985913,20991059103942201877080043889397763800017849687065095100257017253376216813347497342736731946518022207743298494092572335650298,2562385144524194565073247545092500463869366416878063366735529842113726359619541972856507587960174197119230942391373510139,171958756179494517777039719541946481049746224636437259061305485323198905216628971627888245396275879224633229292526652770670982652,2046429270117960587393277612792614776452020941845436814187661990045721069933259646486312569488420117169401178184039507147892595996159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 121079069413061591633584502126721418551502740697051038922047035072328866638428322936058725714591533181450307528357120868737838951042973834698902529434474988990937407090097713777538761552250001942458422580126590315970011569238588727075176725874449449655805224397709820281724916448401875873556631268576943681002744949501844024079265745155534968220090534764957994189527420681895753639844450476130131927912404536440289606910238661515083622403770287059674230758861274684469963525946313816143788610707257541469212337350200803835431902488527876551323647604175278519077982413135541334705243304549471853726599203480151304786552135939384274298408787736053305116550974549963606482860780623817521442895720131890914211989012266416127760678758682112625400872537481370821431672197514435122097076383990003011184422670196287053240497456617318749561311636738202118069883716471644014435652609129651799775041978508383697637930032941938862065090814691413201669651677286328746291616195704498850849528375179388303283411321398229016720330122897593083055220852468301175449623733153212297619941980513617698977493785803728864266174599470188657848590428775003020215142319367582204618436413212622272389366224096342042923202973421980121601341410161838539517697086586599987383981203479011534789657799631518700838931204267063564524263894652635045863872584301935297223029261128134231821958127788610109782205346339095165864281048000246187758554135778226275251087607999146088531301150855228113277079502623056881666790416702018354903366402342569841415703319910290734758733500725845590140607455387084340274050568991068315591898913618777116652652332136518379886280787878774768437026099860012407386798927597588932023265556334672431138055304760974764334344648774715508338569795117417531488028770048233708921447660901926294331375684714064667042735160708461049674666319903449572965345472869157768390535165582241230603220399208699680927553099491940072589094287012333903570702244499241313718413315375437698210953459106772831080612664984267767055270212684343260262088030320902966329979887796745351447232040339389806900505984506891058791990363402054667759523874614353396839040797340164447296848160426475811505199211893075857891972509456059425435861298695320330412071189496489902311648703400482387019395730920843559757500626751832483015241506502786527616723610722955397031361018473195767538217883266038216453078665717616579595434815145370887347330491761230208480705827626440468241049868776803473286934879795162185784775775607645780394849267555299533572588522439196494334580716751063777759744056647715773041521722259148934559474854843887751650944866528847893667024950047720046482286461022673845739789409569309364280317651414125477005004977978187811126478971575398615585863096745758934334470692229481013981541738104684227050154385541517250592269531987606321159709940443581247128023921239283837294309134225696161190699211644772918417808763175191585375672879435098856624209958879158100261785201526787785394831329102450490584766201586825915799345553657461020158312708518577465475552974185051931468794522809595223786387363332328)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [115656872318617111779566037853485315644,69453588510942875082608363883473894924353801468910434196236809836341334418868852666557635173879494306,568904646974524569275099420287121933777260455016956052918649296790299818340461299038493086654588220322877986322888359,312791155337426097103790211936090669646691801901004759863309836461963235042568994590558077013984590083018896500176556,69453588510942876236164362184095440914290266444981191337332299673814781897843936644297579174228506402,20991059119949718750335668804288821752079591648758323471408872183528972128957670461180603494698658940256094126947845118474051,38182514079275646952862990468122018446328074438236263007174270641289708117028342664554525369692053532847986816987,38182514079275646952862990468122018446328074438236263007174270639462741753033093304975510562846686792546663905263,590005340509356645012166070974946435217066668346568306130457117297182768218711062570964883812879440429942551628990947834400814845137913708527471093239363578,4146763535977648884992334835387370213602883946090801170792398943638432947610978454662517771049922585388302851318200193015290445993474369650487559067469642577919]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 22773921298960428062142183289511680229149540676408165729774766277416958228361283166562354224336194847303604875937706697456747556832476406831279687085634892773108544429778524854562088915839104081467862286980570640449276352228226743274852575201861703743882265465680349491432690201841639022041384896629610500392297200162088947504751652378790740658016038568053623200043022502705291849804958115823037634213001082992020976171742098167067176279307580371719077023822262041564647937214091601472576822219434450885818471607279714411261594050788520070812891879771583138720532905095970879210343018573370865132836767257350533434622746543341927111382534929982251135812399093216679798038285090071719151511921952986109050148956925183711665151192527135506240704716745774521986219116706744447329535488093730607901105889015894071344150412298566280644016091489477881592465459207241762491641561458374520354156209521400630984130956933550504123615553946443266062689125813846420589131352239761235575756834424544454154188454511175401546513694677907023002650890049481344889137406536934842043030572395227412187047215924943596665315034846298813577975570723091223261568250964644358336664941907161938118371085850593335193678674610960309681395138078498775185450351613593658694228324286990762947985622021644589429351804845198708550802052423964147187260840749788101699978066686356242030668320713798851230441276889941899157152382904719784949829844939948279522537497268160837310792986057129945935615119599274468618243971476128493283210626785388398192829096970018354968750804381221547017623409870791170072211994770586740503919680659887800931075746044046974137842923487114226864667066376691786111010747192345368063412788639316059249372839973661183177638395387874776914178118542386947606643016171785648463048153267287978643088510518963203513566631789937522902160440207410376886173141954445112496759331520314795944541398056216913665085803661483111641299847811693149687689691961703173793985075429802561430864689625181449148431925036010211410265493736172189307585129839469091841139300588207406945586503803065964866426300291764024472364607034910728699632279343503552650754782874498527487139127779461211598131881831226793098445574519333668405422491471037249352581696693832780211692899047899287941020796225047119085690100928247264253829927449889895802393631541651026518467157633663838648111088837405954889613583189543509486370943654780995313896842886991413729362295327554940831091610966820183726868078666915672229756129808719385704200575723118372421134794653200837209408899719886845509107472140563713583983975847550499107504033682773512675352858790403615432729989023097975085208761766747964570864789521667043570477049067278376687802376164606141957814390943022578213626003937245895893213731805294182432965110396092897148374305741108869303940856536)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221253777206430982466294369371939008032405872855736845313700725052566788655512302832232544453]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 198 s20 14336 (Replay.Compact.unpack 198 14336 3230920004958312979057273726206008432759063457288454732348133180086980031391007971701155990450222944160628969262354017767437570399675589009647800714507487393727724548547174435169958784618670638691787533416603787091688633206148497868497564673180931951007494216092348843241171975980974352352870084229841890958741811324245710948366030638223450169868952528788936133271272241728888451012394394721773657421370466570725971288057700531186829985671939064932953780355924661401120210698234230556549488712026497269203308086034019887859022620240292357392800284009599116551396760340084119132268871128366049562162383688107838014736033593586963080304696273026187235773589540920401585381229236133722063920300715245608501001309626723265615431233076160409702693114652507797769166582609311664404631186596914640193989491903665009854855570964861390277633719447696203983501082464886690602815320046964039733880505217888792435259767490875621567679789941228015453786652101478204624759658917293710981113434787033846346177718428988539657602692766016736575462898491939912812)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109659836636730376865066111682310800325116600439406600 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14533
  rw [show get s21 14533 = 32566525340634699967235109659836636730376865066111682310800325116600439406600 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109659836636730376865066111682310800325116600439406600)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109659836636730376865066111682310800325116600439406600 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109659836636730376865066111682310800325116600439406600 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=52 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b26,b38,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b80,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b26 : total t p u 26 = false := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b26 b38 b48 b49 b60 b61 b62 b63 b65 b72 b76 b77 b80 b86 b112 b113 b125 b127
