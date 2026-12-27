import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 653673446876986924340606976004) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4342031))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79720028971023) (leaf 44532435656713))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 688339998553290462583100424198)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4276503)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))) (.fork (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 34636831121435)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428443107331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 57728186064937)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 58827831877675) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (.fork (leaf 65424633258007) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 35738356244535)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4325695) (leaf 35738356228129))) (.fork (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042021381))) (.fork (.fork (leaf 56630687948871) (leaf 807196751205662003570263212038)) (.fork (leaf 4342087) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4342095) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 53332555800661) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 851768033450220264447797690392) (leaf 4276569)))) (.fork (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555767837) (leaf 53332690034775)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4325729)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 70926084186193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 69826975162455))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847)))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 114908697010193)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 101716973527189) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4456855) (leaf 119307280490521))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 105014032031895)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 4555175) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 135802505322675)) (.fork (leaf 135801968418967) (leaf 135802505322647))) (.fork (.fork (leaf 135801968320663) (leaf 135801968189495)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 136901614280857))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108040132263515553860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 4424133) (leaf 4587973))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4473301) (leaf 4522453))) (.fork (.fork (leaf 4587989) (leaf 135804116066455)) (.fork (leaf 136905775325399) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (.fork (leaf 4588005) (leaf 135805726941411)) (.fork (leaf 135805190037703) (.fork (leaf 136905372803301) (leaf 136904835899593)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902752075886) (leaf 4456943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 141303956300021) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 98416558759961))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000454344751) (leaf 138000856997941)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 14228217940) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 131953610063926)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 138551351017536) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 2891915) (leaf 3022859))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25703874576))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 29461970960)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 32548978704))) (.fork (.fork (leaf 33891155984) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 49 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3137683)) (.fork (leaf 3350675) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4071571) (leaf 4137107))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2891811) (leaf 3022883)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22482894894) (.fork (leaf 23690854446) (leaf 24764596270)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 38 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20335476790))) (.fork (.fork (leaf 21543436342) (leaf 23690919990)) (.fork (leaf 24764661814) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31475630144)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22483107912) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 20872527948)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 38 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 23020011596) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 30670422092) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322456660)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 20738375764) (leaf 21543682132))) (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 27449262164))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 33891713108) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 22483435632) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22483533948))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 653673446876986924340606976004) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4342031))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79720028971023) (leaf 44532435656713))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 688339998553290462583100424198)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4276503)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))) (.fork (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 34636831121435)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 57728186064937)))))) (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 58827831877675) (.fork (leaf 95111044505643) (leaf 95110776053797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (.fork (leaf 65424633258007) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 35738356244535)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) (.fork (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4325695) (leaf 35738356228129))) (.fork (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042021381))) (.fork (.fork (leaf 56630687948871) (leaf 807196751205662003570263212038)) (.fork (leaf 4342087) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))))) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4342095) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 53332555800661) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 851768033450220264447797690392) (leaf 4276569)))) (.fork (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555767837) (leaf 53332690034775)))))) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 70926084186193)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 69826975162455))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 85221748859011) (leaf 111610833232003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847)))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 114908697010193)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 101716973527189) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4456855) (leaf 119307280490521))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 105014032031895)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 4555175) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 135802505322675)) (.fork (leaf 135801968418967) (leaf 135802505322647))) (.fork (.fork (leaf 135801968320663) (leaf 135801968189495)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 136901614280857))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 4424133) (leaf 4587973))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4473301) (leaf 4522453))) (.fork (.fork (leaf 4587989) (leaf 135804116066455)) (.fork (leaf 136905775325399) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (.fork (leaf 4588005) (leaf 135805726941411)) (.fork (leaf 135805190037703) (.fork (leaf 136905372803301) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902752075886) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 141303956300021) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2105473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 98416558759961))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000454344751) (leaf 138000856997941)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 14228217940) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 138551351017536) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 2891915) (leaf 3022859))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25703874576))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 29461970960)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 32548978704))) (.fork (.fork (leaf 33891155984) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))))) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3137683)) (.fork (leaf 3350675) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4071571) (leaf 4137107))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2891811) (leaf 3022883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22482894894) (.fork (leaf 23690854446) (leaf 24764596270)))))) (.fork (.fork (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20335476790))) (.fork (.fork (leaf 21543436342) (leaf 23690919990)) (.fork (leaf 24764661814) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272)))))) (.fork (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31475630144)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22483107912) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 20872527948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 23020011596) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 30670422092) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322456660)))))) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 20738375764) (leaf 21543682132))) (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 27449262164))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 33891713108) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 22483435632) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22483533948))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303541414093430067200,2416720113589386319141960028172,244597423605448176702958263867608043538,200727545178449032575217684647669960726,2795589178279578608743152335584827031729545696354209435675,43567507215594198805125342282715165,42512821916204311943080085215842334,180786690887057399296261342489443831840,180786690887057399296261375476134842402,4536095224758256227553485590563,32886730854116157514563312765433374896712696565799,36348583891762914624401709066096682,40161567950068951842328705229721645,334986226631124635566015799560618381358,1644360053834124851059899494347431228936242,204715716399240931661029344854877540404,43567269502090665129625028923592759,20203191553824763773782839824879680,37930991825226651537490,196739373710084838569004015051107209326,244597423595527730689204753130610757744,180786691055417244786286724495748370546,233962301555033768375663631139632320629,3169205089899514502266808701046,334986226631124635566015735788138664055,145237708921,143085244538,3644650234838908657026756776059,337644439194149424428049649083057311870,3644650234838908665822849798271,337644682622678749505226878858565652609,271179793743935201530920368754601496706,147387617411,149531234436,129667010693,146314006662,139865002119,29856826167367962444069992996016264,146311647369,3644632100508856551023087980684,16227651028448488187694398508830862,26854801702185222375792807223038097,304677643984648196863725715,233962301564917945434128989302559871124,37930991825220477128854,212692057929625910616795628322530791576,329668097554835392535778668967513034905,3169281252668872079474821173410,25962752021863400093065534578921645,212692057335377215059369014069516308655,36348613611995264012430942070116530,1644360053834124851057981014944967000494260,20528096378630978767029331365859512,196739374185455023761037313553412001978,24016036828635119678110564402598076,265862232723678546680097515606527971517,265862232723678548598829126245079847102,36749823655796004884673,418008177846759141854978108394665496901613305603189321901748293971,3169205088866370713557492830548,90986193825685377104644462215445135714122268971363,43162096766047774152942870219264366,2896553964591018391556215411051490582794607,28052053951421342465290056798473515068639600905895009446659500535123284389,24989711368122979023220606944547239,28052053951421342465290056798473515068639600905895010184655381866332066216,751328401830199965595201289394025873053751355124289973,229802425970043637475656145293095124661612618678010390497323551981790517563830,229802425970043637475656145293095035442295610621250388220206154226583560982999,28052054069900281989344444465772769570962623045140909033110320410411700731,568963797815795878090974018197137077761364505542716470337402896372069306485673008953139042271004962427389,162183341597350135446152336746872181247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4609265840714368290777503895943430256153848529990437172825229834590262252406105880943330469818673551656968701058254223579386263876253481352742836783421986671056142837641961533703011186317197006272087258794441538834923340772008072765158404475467139261578853355921527138284960357610523601389927396738885450465326928082238136849309907056812039742356881942760785049485011682405189824986759311013124080537549291062601460237650911743162553455640318692318837897034466360561201524023910814910395276175755348705631132784809829040801127659087579517601985560692103411063642920634421694892506522395813335400193205098364956763635203178775866958039065444055302700908525115587544592446880271629395907750339864948835964405870468741380374610087698557648261802053387064879044027142808182013557971272078420295326358085223165127810758538539539913476634196752222180983260772588068680768090527915123499490460829306747827298325243398080867062713127960216145286635826096081251649639197432560926993153387034082427722207386824122226932175112797388793630963386436271060595978016726821796585475093440201120607359907231668084377502179544690945433644233951562032770534304175992477230194352529944802194096570809826580501456267269838902265141643857785495925508757624822002674580792748101898592030570701143783962967938454358227179021466410597069444303285534038224556893486514963057132946303831352726913327673821157388415781207453225787778589968024284843244067713146111914513156953289634251041757955778018514520003799490894581841786780807625342753669429241751382736487595127104384716390543468379875386944010757462107735127215381991892029388148701475490462439564495571126422268747405987649009538432130626069548588774561998404188743640442664434995052781820988215710174324006770608280911630359257090784253180046091926668903155786949401779787514930082479945963862690800321218351631368323635761441551347959754325352593073878384213284077102006287096349370520519285253497673207492403400187577108349379812249775621271454370151126782844494984851381003203167290842038159663311539104215716621304110074408513031267804981193263252106633770803446465655101339235023717230388210605829082804491958816571074084715378501538369696433235230641858699074518788431792763684096276445953786386691245681251135993719554312387697233047691104002367798281647959226378313222849347656849743437487418487369107032949483030311041528459931269863736185669346105448347778994304816480310979877599165541412054796183866918161739184946631555229572705594109198270449413605224524046781100787885119488454246984394999864405486003507755326290145985339577884372144316285334883135341685420187025013521065983581668540574545271927291212867683117776186821122849140843265104348098798236063569422837012367798068361359645438105434975594941537072827335658762413217426202265434997180536812752149609477882346523718261685905370413522315538983811159525572592109555762428697717704112100910355976387240285837469567692459471175399647210015893063590946760369842900215170938525328830024204898303698126407089370074879039047167433109059652877068480473624771533074568234845417319526735904990987721490476165361009956033144695689358798505965528313058905219729623579294628926980686)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017006,271180037251692689122488069898568995397,271179793743935201531046476141237637702,2221527468443259419003644089892925992604231,1687921509249808476387323825459831031239248,212690516010896621932307325074059301459,265862232723678548598829143839681811031,32454242362093741088905258800255578,2911758290802637286683556647515,289791500535351403257753963260164870749,1408686132440504643367843137582360346667255744609496149408056800242515097658912474481967575521583688286535378392948114205243238093407,4437082994599965164110731022944,25962603507745050016945417319125602,289791500822561956476607493682885169763,2341300881777161219535163002771723456516708,311059879228909325849004238567654429285,311059148824479106845913790120268010086,122047429718497046194311240301905140033911867413103,32453915510862602248077773164221041,42594189297145527381072347183256179,244591987919657472650655796081387278969,4912455596463820795857493037690,2177964678688214697677821434996383518560894,685879352870119953820046191224656377792988981120474024070658089858626606581315802482651605582353749184851232069620351,44542568424457712653901311507501698,41945152189828673927506035142103686,2733473160643470340087429075591,999813279286761791826310117152228161210990778504024714,180789044280418483373714350468254405262,3268289863133308068728265839247,291121134486348403863161126539186868880,676028851321021334016976431199620474341719046302857662403671016507565176138441499829798039018632520274649575072043666,565210708893661861232441630917966560514932279604673593650066441308124083656105594985195415176768695034880933849305747,200727545178486508832921899181491557013,24502874109260193320881697697501847,2177945402285968896952347396363626518450840,32453915510862602248077773164024484,25962752096817538833002882751959719,42837340469862738669863241236419246,43486615319706200879726026239840945,679722789401933316443928639315885219736224097930761828258268894043548613859523698332321058282004272797026794745205431,45434994447018386152554990564086457,138791064250,138792374971,138791195324,138790015677,138790277822,138790802111,138791981760,138792112833,138792243906,138793685699,41944676733798531495709248820712132,41944914447302065171209562179834565,42269195287456958222492404841288391,42269433000960491897992718200410824,145238495945,145237971658,145238627019,145238889164,666178349771922714213906671174584570890449111485241300736683943156503745695567197176944472454911291364447918074467021,146312368846,146312434383,140937761490,140937827027,140938351316,140939924181,140940448470,42593713841115384949275560861864663,142011306712,142012093145,142014452442,42918232394773811676058716882440923,42918707850803954107855503203832540,143087669981,143085048542,143084983007,143086818016,143086949089,143087080162,143087407843,43242988661935772078342186262139620,144158790373,144159511270,144159576807,144160363240,147384472297,147385389802,147386438379,147386045164,148457951982,148461097711,148459786992,148459918066,680954102095570643918511311212138426067354013711665843237164553183095891359878651156224822300493134729750403570832115,44867086978116139380684467528078068,149531955957,149531693814,150607008503,150605697784,150606615289,150605435642,690804603644669263721581071237174329518623948529282204904151626534157321802752953809078388864214363639952060568408827,42269848960903835281478738002481916,132933509403897990269499990891456271101,43162037289307330768059620097659646,44542112777886345611356556604084991,44867027501375695995801217406472960,45435014256477161523720047385776897,44218069680258061298283212308615938,162184964378319169524951593471523164931,25963197756440607443559670334100228,40242836246231619887554211526120197,499951136130883505037772003372947114194508503658482107394806680171431664549347311717864640424455225910400075954230022,37159692081219635016118158491751175,4700814522360816914288995351122489271578295023060016011891983240238511271393685935493375220081743472792573778116210692872,2931508511770125558515583161097,2931520601028285667213412930314,29857420399139886651724736125899531,3169281252668908119266956415756,3169281252668872081673844429581,4437086614293784211702045217551,4437010451524426632295009489680,4437086614293820249297304687377,3644650234838872628229737812754,4912455596463784758257938600723,29856974740725743914825768683082516,3307908780684068547398021354261,3307908778618033211142551573270,3307908780684086572792720855831,2931567749578026538715247285017,2931509719957967308410813944602,2753243933792595895187973280539,3347527697054273456135469601564,3565412400770423373424914338589,4912455596463820795851050586910,4912437462133768681051288769311,280485769175762097949789580204547707681,4892646137836059539611008308002,3406956072347351475513652417315,4437086614293820240499064181540,4437086614293820249297305211685,4437086614293820249295157203750,3149396840492666722633322009383,3169281252668908119269104423720,3644650234838908665829293298473,3644650234838908665829292249898,3307908780684086572791647114027,3307908780684086572792722690860,2674006099871630507778622296877,2931567749577900431328611144494,2931567749578026538715785073455,2931567749578026538715784155952,2931567748397308810611199841073,4496476307207549781085215986482,29856826167367962444069992995918644,24014927634359034497631122274652981,28559851265248772635984480359682870,25962603507745050016945417319617335,3644649025913053013600563106616,36348613611995264012428742509990713,40242687689799242252902669551702842,36348613544294680262278551577203515,40242836246231324739633639013782332,24015492193046716318264766279848766,29858083935000943687647064321692479,25962752096817538851015082238055232,171958756401411550043645540811460293152090007685386695771070322013430793339771127816419754558648540605996103764004148969868464962,171958756401406621635879235468005940702251109977455306516113426673074592705437468201236182949779471895891605696536056150077051715,171958756401418937468777087512520758115347247960773831450755212359182624101958412886403672092658250992285773823679998682923635525,4549711394572603867728902718383357571207631687,3211666669366701461346791100682493295813825353,354244615838900883189965544579389297483,303082807254490927556011996220332708685,16415090826825700055800637296482070841635935056,501182448824520832512488190755233188081677703290167242814650464526224785777422627741647232512580707118570163365057361,36997412994932236559161740448928594,28559851372847745428279746837877587,265862394982955378107340423002442961748,28559851377683448706738262461387605,24709468019660255065066400352870991453941553796553841949610838,108163253709872121097190598311940256327146248868699,27098557114181036642074973939635036,5527941436435529781595289909910107469299529752007141777715257695197228883584157656102608741281358997743387341063916196702,29856974723800339718400574065513312,305740289611161949215212099532488086370,3308016377443467720003592459107,244591987919657472651178308204752180068,212690516020836410021178806148493480805,212690516020761455292052988652118086502,3746884554131760994724474461358798584930210664,5538028350021806768268985469687038009219197515467718131448267970471240181573175528386587452023931435441298466812761052009,285799435537612702230394078295844393837,37271235744338771046743984843775147452270414762863,2880193821469335973430541766318724724396913,40891804032532165086670311747457906,233962301564954213651349218352329397107,171958756401411549592505171132971009963575471572046941019256992701146434760536733421983414185225156436854199307275439981239309173,25962752021863695313050305719440246,28559851377683448706725066174370679,233962301564917945138872997732151694201,28559851265248772599960081387230075,334986226631124635565961729976810869628,24015403015424558907461287151801213,36997412994932236559161740448994174,24015403003335005581424214561461120,36997412994932088985341109347816324,334986226631124635566015755579347964805,60668581112232381681842144953609831217031139583101666813416327,337644682622694467902191211262225814409,37159860451945310204367207345001355,11280538137644487117459915507465246349910508161107757503372,171958756401414012217929146245813915584571677778212278587682103416019160853876673110108968106092016195545984653913617243943572366,303084186616800300898129499820508058511,212690516010896621932289288684243522448,372204042546194121397460360335843201939,25962752021863400093087530986476436,40891843652660117640549271938536342,4728248039213607473803321072649480717419746199,305742966938750860027394045231904461721,29856974723799896564089489206973339,1481023850745019875295676635358312045745052,253903155390880393044860577660962050973,180786690887019922300633359198328099743,29856974740725743986881163159966626,24014927634359181999515117696553892,41216362206313673940457628393935782,7405832655303098032860191661279645585153106096633852203945,27098388731364037204309181976843178,7405832655303098032860191661111268814701209764465127920555,7171852665026073365665195712529478176565888393052274446602071262172078,353595011675925481313622101479824364463,116933333724601831631168808249352161979095040955315,40891873363221060705815666282468276,337644682622694467901488632115015619509,305741587804222453913786439643521487798,2931567749430452586125570872248,24015403004543931401038843735184313,882052314252975424582828020148779294509646996584400318874365531069,36348613616830967308897256181633983,36348613616830967416983647238525889,337644682622688423272967090107370574786,2901980534962489597410538748409165874566083,37322139518890043049210806425490373,25962752021863252519134941309998023,134470283546630348015702813886870229444198434116555,29856974723799896564157659196330957,2931567749430542671314674815950,4912455596463820727671933408209,2931567750906282192812317610962,13471261792859106092296916727057369904702591955,36348613611995263976402144514282453,200727545010072261828227523482348884951,1742442458415276322546730454003616658527196,3308016377443467720003590493149,200727545010089187232423986059018802142,25962128096456822748526503732974559,334986226591504507318584238012697940960,200727545178486508242608070025156170723,40242806545342526317202417183527909,334985658634503496390561780943600489446,41945340308347576014570147870249959,11330096293040006539402480719477573655202960360,26449272401930183902095358774318057,36348613544294680208219958858781674,99064255467,196739779833637423912041247776539153388,2814859607507293618933214021940750292456429,271182714529760371142857923549102609391,446096283949101959950210034,271182714529760371142984030935738749940,36429713539850698912568583945589751,353583896776798888393265819896591225849,7405832655303098032851550218666524904986008249998262932474,52093929536524157817854,666200444915589903546320486165120171610206011541668977523435262904879397658009372807816362645168737629337543885558783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1506156662442463141630593519652721126131640777193185274927656362700322639050305287437859864168908099933706390036958120614059889735551879959381674108483800506833067119929973590616970376522949862636639442454628064556164270188126582068929621335079217671960859227081562971081195528300472101866060474095897994332126119883904070688567258826209676828472860837588163163645841994337506257494677925843169218725700433846068158418282581239554114316830333602269660711420155851750137126793451703068343751615804033410080727672850235269429086009739291136303149439604531263042923081949619730738692473402091472472407712664448354775234329405452838413510521820820026309590928450763927311601129326738017931659637511130834302921185608272338864630805562986780730872290467654400375368130971714591386472200027491831353377621780241940495818515881919092529390309132394770542965548139835081578685162516509313039060715231595918665661719612530264745201737190360440636824907417521172342057627747478746141221250138126112386479532274421280315958691652654225598472447977698645635237463830245206153650421385528450480184306583298170186534562119391037414187615019372905544196672479756285522692318142995484921391716182549688435204778114220073418159831719262134957384896259258849431078011267852586696161246001766033571679341589042652452175215883428455648242361832503045245261076858799654657687837332968876228483922590424075263118404136501594842731914940857445576992215125813716828516901179150673789387651629695081041762053892256007370420713834755819686288353292830741381514818535929614186282548112892463953195886751468506862284781319108126340501924672269326635162573383085784732794951366108909208702967943194309540697652621232052164094314633237712908320718010057138438886990045108928617150158508881517584817594842039354647616146678907411813302908960434591132604678133844902775657569720243744245905609521543874131501101715517663137845383715195939195538198960720350466092852794426173490249376433496236889881978354812154107685469711618740087491678169622796280125443607928804110169109606960949577441827273656822337828790225125068200031601323538661825692043812247883108741729820913447944406845505832878643471605131099460152446445236132377880470780099017966978482493194953165030047285797626140357993648665198319851504858575652567737832258830310214586207361466257108179062343723966970913437180616703296441115539574162037915843555798207425205762126022021899000859085889594078206308045422961869678314310885173008119207319632765168355026015248710470916398181094397240749541506514950009609312927819472451960685722293727882032888268265304869140648640359341160451979712690699248542633109879908578400957215057722643420630723191927776069811883913466977103113991979211806989154834023923746344291103413266819370415029853731094038675643517103170603746893425550477775615625592373376245056131755873216526956979515837187511064725779461173432002857463936925082474645164662129462283434917363387574236248676278620884659720291670945626955255020190551302723977411514920606448924079102591591908928771511425968016213267153917583300342176933345493224168195011232411817829045432138158647472139448160923539411177407481051412303242060256297289662599939400320954822473370879926545474264556721674663736158731693397437411368733248766043326288263780087272847148808007188840392237318977082858713927481110258065620031351094729380026538316671821910712154283004116473720523654016282598113851045561895332556786014223509097763780982777014129533299875028880029779085410971007646997598216558659498608731382394884949606391055749346570177548121740499174696781903085802519157658500252939478826820929641350599404195313859397551433379007922498223321717976982988554854536036269926684026517986004353349373594997072564884828097113433831235471319971494071521878136900078620147791238090965987812276612508044589535324141366518454654080305342489199307418664401417204574912152774355456464936677330602637026584809988811104580349126287400010043087531259788564036203050252801387117822879166339124624403217407718379417145157529260612352215248087360792970151945102873420394867679301111979288626912375085162140496755293629365449720774435277685)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [676028851321021334016976431199620474341719047075907181365071248585877377518488302552422043104240223765713812101108737,171958756401418937919807378216421686831305924486228432836472372434079638129400513552703026558347605944383390848420959377722283010,666178349771922714213906671174584570890449112258290819698084175234815947075613999899568476540518994855512155103532036,19148843016445345784024781799429127,271182714559505990934601981783142306825,334986226591504507170451836862151267338,28559851264039846780347651235779596,7405832655303098032851550218666524904986062293192180732942,680954102095570643918511311212138426067354014484715362198564785261408092739925453878848826386100838220814640599897104,289791500574969112473386983034631885843,289791500535351403996074101564446774293,9024387452232821558911250618473614195940164889310489744410,79197344799,7258713083013303670230472422430194903333420135508447859746,128983942544662694295178733459481759675131256476711,9119519460974340219751342997489752648454932300678655817091892593471106580376012936765206093429695529927939114,34238985495088146722386423364817963,2765985240045132897769147393483157471630380,285803329829580036330057194135986017326,334986226591504509679803576414528869423,334986226631124635565997741180838482994,40242836260739172444772137492321331,690804603644669263721814780380209862161670223938698117008241872583381140491099366926279332664693300368057837008557109,36348583901434321181318742463747127,7405832655303098032862185503273322958962461807224272720952,25962752096817538851017280993006650,200727545634048443732645679314963469372,353584951521513355536728045205090014270,36348613544293647100473241506714687,303083537579696611560004540344373089344,25962752096817538850997489246409794,40242687689799242252957645939315780,24015403000916416018380011912565829,3169205089899388377286107468871,329668746621658110463587248389175546954,904041075565377901303083763644125965554756691874288717,24016086405474498940258565040116815,24015403015424706445376282910921808,291121134486348403863161152928271242327,29856964832369726425382651124257885,244591987919657472651088141645614847070,16415090826825700055800632573809323406120719455,25962752021862366931282223063635041,212690516020836410021160769758677701730,1377018814961397298710094143134070100016189727008232547,265862475865004573717246933364547753060,27098388727737259745465289083917414,3644650234838872628229469377640,196739779833647096794409754901029819498,24014927625896258540359344638301292,4152127990820226573958276153550868164364326363594021326639509989856366,353584951561122601090581810463697343600,289792230989307687936742755783931466867,305741506674584039602324779197553579125,32453885800303577860326058170487929,350936555684355638941192705867319153787,116932263533857540553524040141639520911905914098815,25962742176372263093350481607529600,22554663466326436531393935880426625,40891843652658051298895665718629508,29856974740725743986942745207379077,36348613611995264102518327780742278,24015403004542750683297541253534856,337644682622688419878622027969315345545,24014927634359919941346655232824459,180789044280397931634582743388680098957,24502874167286566609022247913329807,334985658654325046490110490913550374032,24014897915335315691232747059418258,25962742176372263093370273354126483,212690516020836410021178788556307436692,212690516010915964745421141548668556437,204721639615668693855384491907104248983,35537247862103076625400500556862617,22124680539817591831485038769703506774580434074,25962752096817538760938691644265628,37321971167507476194809173950993566,271182714549567412066571908728794911904,36348583901434320983125169118155938,351586159847331051444157930458828608675,499951136130883511326451715477724131852371163627364998015537282122488927286011252993501345965136313246595089428485285,25962742176372263003291684005385382,353583896776796470836774495817057768616,180786691055417244786286724494137726122,359053624936848659371365549,290171713245603732843435183,233962301257901561250849151631009780913,2703702151933648721566110946482,24015403004542750683273349849846963,2693930422095688636439908979894,2703962104782417766923493151928,162184233775764140360870569237741704378,370973870077892906436747544704749048947677149938109105031860737657223526188074812019648596844026769220731175912769964255744201920,25962752021862366931282220647486658,24014917728420573355390289171453133,29856964820279730161315023364265206,233962301555033768375591571344690517273,50825521806419272311473159798975916916041957005400540793804062,29856964820279139865504664390112610,29856964820280025435358374872520036,128627488217473129243536694396812028085829345482097,334986226591504511303098972332470572406,2931567749135250637747737105783,40891843652660117082052339804411258,253903155390880393044860584262595712380,233962301564954213651295159763369727357,271180037271499730046202059476307809662,36347989616469513300632327317919105,29857420400348812579478538015905154,22068687851210498055109441380160900,334986226591490000208748862462601467269,334986226591490000208748882253810767238,233962301564954213651331188547771995527,4912455596463820795849171539337,23853846944154740722340333189535115,233962301555033768375663628940072195468,36348613544294975410161736666748302,20991059131031081742661039485840568933380262448419837221205252279428050867362972192533713738986751940416455773502936541402511,2901971892952276043554826052449351789286800,297767842749079284046912370052380005777,180786691055417244786412825285314876818,568963797815901823856555072923608903054174101481070446082598672981435599342115289789157643108018376775059,334986226631124635566015729183552705940,116933333969600480352173641170382078465030152787349,25962603507745050016945417319388566,334986226631124635565745513205910476183,2744207168562173014554587298287595617523096,3169243775968373949579543352732,246643448628519642595595745,568963797815901823856554924697973993059575141396445920779359232023366468210408254675616061336618434401762,334986226591506928859320080425771865572,87588128282404276027966547683332450924312215044710059729491430,1595459957349382108992000183049648198050710214917854695,14274088619335996136739944808491782799710492141,568963797815901823856554924697973993059575141798253994624320779697944882945834010625133029417675368011247,2221527468443190093150157105741467644335609,332937597488936434269849277512065419683170848172017432113437124580502235354618,38182514128550852534541503432138478937025406388646129231905525805761675795488177728947544578878218194526194996735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 361193822659256596235752912906360215425822526881537818867388110721579682962429185864448331279974607997336400841682978970402819403742153832261459475629380884461565868421262354782525948850809688713633184343674820171235000779447512292246977059169028586634485382793594596717773861493401925905824838478620767863270427689599271467965895329880099289634329405308860975438718693366899812028873872564209118524580062915883900520871190759620428467748687178806368141485792540727824742674261836252134806809492929190792133983193754366365846482976676900357971592443522163366159214494574041294114693943587284984839117506404244695520789933733500694737866930123255369433499900149732047383402457986303535955957994644411085452757895841157332981249083591458491653619239627374793208076297477002594837925982728478437839502464705123444190666509673807969782758196909379774747362597828284371503223872705274357558661909384975800032435205699648409429662138452976867890619954765590685657659689672417557956577598185485608988556499378126624233748673577977999239779887185692689257746905458868150348028885420467380610098298845539508241178204211478395978464042695332922399609180365534459072083664951038270809356119769059422899220849927258115962690457865389074362604246400872483649641924956434494423711451091984865111553107139944098552884614419484101465083415512006883397145496333819384574696173476167333363439907536929689379592297971774035866911428907830248763741454356311241457816972829314290070032269868431281818813749114383199882877748654498724117103256410043131195684171690498719331136921078492503947087523906033110491539027616391504328403658629633253529163743076207675288120125486915792378431622810003981768047553057436535293737343355745706350413625172054575292702252242701986013529379483738682776703761753142799364482620834681422613482083717019085824812144985617200981845311110919033073316840459980112230241398116045760775384277549020683060672438375394447934268025679454278958228521301800544990051157605621888709072049666022836941256294609289902304116585745717553833239390755866340147122168175268561746587656750610352455222366069811002153445633356086871760625561666804659082294295115384173755559373789675783401992832349578090237374127605830208355808479758662606464633800319198790127322085195070058653466429358496089656815743340589327856576428365584545300908955999378433113284476842038152717592608650598049314242183436702770521125147017513431097540125726390529276739381232475495404070963583579504160650750195319079073388562560369753780865827714658392269276191062093502727605339216900534977793225529164132945168415737152209785717441946490015359962095073899133630655357924178750980883241182373178197281564273191491044572868765349235665153743956091168697115614133160275805539179412096206538039897012619308967688306788795660923835675223635901931573113068934988324885112317062365784072470149601917318756951173536577145970011389759719631032912029803892700901590311650288030174755884356644293071128351194669291235582726869162178841745723325786851199056648527365905980403088189424373823583031263710830915418077217568105264887043216994657903619730755100319049812747364014012703674886338644830638205802277002217673423203569488132289304810836055583659493977178913221561584677822977017899926722465672609581529635855281214062671251578598310385290849050377065167939745258108554351653797305288663007989104073633974858)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226631124636893911086512998192642,16415090826825781324099216635502869290706048524,4912451970867007538901256017595,30994037522090575153807239197202115,4912447133983083493446827644613,271182714549567412066698020513477564103,69453588600573953107489614831295653449655168627495839938886625002852352076465849925020424457836140409,265862475835275876673440246468148991867,271180036974392908297564157524103141244,271179956003212031039557772898600753021,244591987919657471765212120125478967166,212690516010915964745421159140854601599,354244615838900884223001227105633671040,3111206186319429889304193198475727753361649830159513546707432603082158860365853817319903293390429661742566161187267474268177813313413,334985658634503496242735626774791329670,16415090826825700055800632573953440793757128585,110356576607101794592691302802657426512433333409675,28559851265248772599962280142051213,25962128094038380849515685307488142,108524213413721979672592350405842613943800015460247,44706472274588392446716574553257665248911378730847947156884545804130661081701884303745840132136501707393748210921796322564001,201700473971941055743422417741590719434017853577126,3061200655156341463227930959539624819037544177202822880906882861109542192477206337095243355959397468585922728793372240929392854931369,36348613616838051020773140957501357,850780496270947030184693008998123726528879874283497432058440030127,108527915930970443257199668202974454547858703652791,305741587804222453913786512211288922040,200727545010051708318298544116743772089,83125069011206895827265674792395877354929832286957003297837434518111449428268878551558926379358666519871311943612,36348613616830967290882857672153022,5568289090780637728308663646972654529835931405020098395103236747643176502678170799768696949926361151359573328125990377411,29856974740725743986883362989512644,4660951431707867741035386259239476123462838903477007249470671569705745556173418872967319679882843377520187333,5578428951263698047934139795124394885568862907375345515930089101101841959384600760786834127793235418778746090355029022663,44645758369276766894758860017160662042723626923055302785733389982006065076765933201071936935571625422775658846189,36997412994931793837440328041502705,199140794345482287699605245233434311203093951682548,2744234417979515155211373306034811603392501,359054658098656165780101113,6686646050721216801409833132720618927952998985992673478732064332748799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26015317413277909721764702510600915840370021959499342344393032556453122984000094917900514555676063190292755679137556897927850330052030131423998165995933401554725788396405559893025665486128832309676038237537796153701420581124409266798865976069912175513439651738522875734219241293066096332842428481900669169634691036782156893491275744760519931874046085321292261010384067645055977209419229695689950147117256929617100118254597103717297644173307263782258957511003878274653883708426505266340474367805675955407111045535244175937314502193115120390886169491370645827520266604236774037074553825798870185353490541114420841178643020434136149506146663812248453908640459528645129771546371946258541542702930342903967135805054168642622484587821759152623962278757098336817384526511537348991490211460870090449815149979201019176812467829029699647043505543063117236077502612927431124553786517268709023191166760000690910715962547441169508989155980539757747918807754594327774940420424476509790453090145821763143245912986386375472882882103762402319732475571506813466482728770363693884605218545163246048326504495684852295785588439185253152666072021319974441523163801452484924153766413183535729333956268224898929711807198333063340768935870662267931279371010178290313684033534427147341686147926720688468007078671432101030051040672433604190324918880919305243577855891873670027305563106116990815259187861996307964655155699551157537342299398979356243249122148487674819090550285156068740591181869027535960018758197757611046641486008924739428129099074630154395008746296826166834208049388493597121164666738963845701358949007637262094239555377797167079345885086967498137781693325568501164196938948056734790256598447679046753355857606157239459280120107097513663023650322362915761855938867248105540524253272438123852663181467607611782980807108195318457696965730144129482704988762676002741917465838455729905487014909079766123286448180646748831894294885601994046642872376488172938960749775794053194413936451691690245686757459155013055614007070362824812912490914989932943920422303903010856866025360574202561764375759223587262302906223003406132991231729367777789399539031326481459761720805085116236208357030992844355761687900149145788695266370395764013828738326837010742467687370817075831271545118887530490664809329221310462558218686793334439826306038182952508842692716654311277011740284082256274337046502985967829396782462676077089330797128534686269381002366289762517053259936280075376712578425067418745267466171028423911742676115805937963233314012971376759857268853853164551703621903111302247232582995791302179741113377161747351791791851602189730236797591771734600326303799548821335283342312527471229099327585616007125137864335260980892579415706973057304538067699585085159674068656970871465865767293781928665892142910936466825774641096878690263895008051560316908404735693865144198598638666080098641919387934487473152325582948569958136342836749556391581785098030221)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4640293040843154980780466292421096729112886177734030136746288928825533336605486397930429074730701111341639899754442889399,271182714549567408672370972777689913529,4536115777825355249546074102029,54455112777958980425998,1113222590450969265105090139194196091745162025730637825931742299693212257107325080596268797917770100611343,37159692092101738334143883918809360,573829897749123158482543377822569491159459841682130860826658110380677645433799552672287736164490250527143943437654289,23853123972658047252902510973786386,21905457970150020451226353882208531,203386325559850936588295129537867520276,36835133924361464179372770690439445,4912437462133696564074226686231,3644650234838854561045811730712,24016086405474351366305971874011417,3169281252668745956693143197978,2931508511770089520916028692763,23853846944154740722340325673244956,3169280050826692261144004303133,4437082994599965161911707769118,3644649025913052998207131883807,25962752096817538851015081432750368,5546266388730122256313482352929,5437269626206829298261298420002,5397713584015876623325587446051,5159816296010221388152397011236,22068687852418981315028874801879333,40891843652658051298917663467378982,20991059131032585195288986598684287943274648985135306742679520716100105810114597016507651447542100843703449436794896494205223,29856974740725743968868964479965480,24502874146737336648951355551455529,29856964820279730161315023095765291,19797969284462789248651317559695660,16226640818596233474598515771611437,171958756401414012669032819947541049740886819247853525906429816169656992985094195946727063861753205551724887420421509027664599342,265862475855098635551324661907005348143,2003795266946496588842850655980383863052592,22068687872975737888951016173574449,1742442458415038590910637794005344580049202,2003795266946496588841817638312256127670579,16414829489969284127477428128339126327112669492,45284896249742786430267034265716436639120685118818303947694766154911630649800564631681480603198517786945825591239062742735157,14274088619335996136739946431877354068587583798,13471261792859105785240637401434445707944925496,379773847114252402230092432531352870677701697499572625090657971537872644308251502770133735574988338014335766151960127012281096505,122047519106602082881585457265569086092315010898234,904032306555553959089378864881746533872071292051986747,107672401642208914133645998553317784974322143137744179550034239,7405832655301804404521746210157450099587636540951109179712,330041766593454182076881217,27422946905149825990960749471701314,26773830569670458128924066040617283,15745110173908939150254142969809128699843418436,4728297049179121278206568344148675895746468165,110355506171332270396682402819027104447519955097926,110355506171332270396523925940045996997198638979399,6669938462343471475432667843990904493600036108279608351048,44645758369276766894758860017160662042723626923053657281176068775963910107583375850566954199705991842912310237568,5449921675937105333832868654438557378262161489627962026170447776819675164568016659336640620548864086902938021,11285505676390860841596344007966289286522083752,212690516010896621932307325074059073961,2482865657495024521249879846918316976511403,5449921675937105333832868654379271828572655597571093681845999567998800932419208690548438337536812564527290805,108524213413721982187621044777635611778373124200893,1617136797513722120375236280231242420722143,44645758369276766894758860015946397641540951168351251674277024050206450445818961529254109830898513383368675138022,25962752096817538832985289760184808,43833949981591875099113,365738052561115274401864581250632889479503471971146938625725569180982031343697238315351041720585541139510695070636525,13493352507223651369160525499743589953161465818749161709289597134724767491647486131008718046895707730402961642665407506630924098896763391]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3653303983772901806529589313593680419841604108873111800859089470756462341955320953074874666930808497368960941363864474280847300171070456665679556078703836372599140064543280551278284459536376389029572156574449213259516941813056355976812761297806599931376000972971045859423488620444361262154972491442711644187089812588999748379486319391485790314468096071040157172421854122481564344429269173600114248322323094508363039722321221874383924663957839129852209005215875074893972647322562409387981318332616976099974496975269093712436976302788945115960182498875676952817308113438450803863878039260277500120281714544685661949427071246138038783239930558182219519982577599934357180185551157171171342998262312186815340379494393177955210253731956354147984958927760770655347557319477556192898563977117504857489716121023563653774511389477346498791174235654619836521552633814900887955479821404952303104709720792044698475532683813701577132603272136043830181402495334507444008043623550228403385361995287288060379507441360481470446569163297315526409020695268685348897140574628676017093969395787105490061688973084732121976569148895635228089882488573301160808017902927343100417137705603319009315212292601264510371648973285188984073527265843855547105824338875145074178864924235174324065877629199061585996792542465951383266708016574065752470091096964565577287593343338280504333529582202707315448214889321740473156135256319388490834053152659790425666452942963548804246337661698613630557679898679550164486894166612177835565778474587407650607881912283875677806054596465300121332832560416309693256205494610445559150911155532624464295476779772897854195441238345065613343634651959369849631922585398030972444668799788618996914261925662877370322857939619837539149904240125205770233025759894408493647313381974210894018232100694034260321075991896346895070545572034156917112181898740908245664166820328638237342158434528228496244148671604810742535311312954841457336247911882792746627737216180246939967695549726636007110523468625930833502620016960835768305278024495326524201943255303634339096762595767879706956981214519331346740228080974791781915523145317719275218253759691745557563130392642199405929156147342251122795404193566616279559890471996566031102308984692468543472161374548127982806823295396189431747501748594839666210860589615106391018524981349119971700842942199787218704246201022200522951144366347688908938980496453158494751709308721855614960905705536522565386710396415602536761917244205907837601285064661116375612640102588686986891177848352188182565405602750095010712555695962213098912042812940969910281796552829269186675400911234795576790471283681352486225122180037261842253809623898242403495565169579823245460057678553364856417402511496170559078040196683142024472453069760035471669196178817929845813777009453328643060313356620229604097541895825716698227682988191057335125858715766770076837398623736700247546302585063012876816659663651481103232935860563345224639297595417496414455359491552437959513302350540791771171343363561674336904676172565527096933835874869059233222865374954637298423512801459406898027170581)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3169280043742926342063968492344,26773998937979609843517163632171836,665273642082166178446395099400675261639668809895981128130510807785487926689072870152519193142445637475139,122688412485,21156353386435786421039844042745169582496073979638694963810603395995082014076955235075392263603392548297775599369727028337479,24989711405600417246976269611572042,167496845283880539923406475666903309134,388070205934956382462778193,28559851264042208053654481267596116,27098557094836009810795287969995607,265865153430275555696502343447651556185,271180036964489387983281088936362646456,44542201954304300019425623144569820,4660955911744899035612835089075546573299729766552239940036867896148926582840412652122969858008420463054789597,122050105807928846778535973530233553192811432614879,63583038065827956744964787890786264568128191339495,2901971893439123215611988925883110001843176,69296061313590883423392262955060124950990218428590895492636435232316275900435291672039162486326156111375748930549,244591987919674398055284643804702350327,44706472274588392446691932439245496320856506404248609354096584830805522530153380843027742511895817928214140469770490623400952,69296061313590883423392253007806150462511871523652417873584887564214444672855707627526552638227447022130103950330,2510135430466771751768579019659155730766847]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 337854239175498628813373075983984250082937524737264439868166921850805405320837406638389098901819659499555724012850646802698362896686383716706771507203104760820692568456378176919501770192542939779993386117676439323302298376073556256748240230201442620223732644456368248305141750532575622413691834730439558682955869618539587418397586776422807866225064001239466328906003789262807728326285119990688216898424718840748632457444820200221420593429198406160339918734481167415757297279238894803010066420148153780712503195362122083964064869596433897999411469393553203200216374102430492256083348885326403260434049118497689546422850641213900051434322458634773527800323473128049043144743867482170331793726672660691003207206655818446741854691157030245649432096370449023628724271919525429064144949009620456125825004586181257015689608298647823187350565560831061646532623675301157453075758526419772290561001376668800273511691584862517101624824150475260300990570855098153750626280770983736699719341306442417799209075895388688593897755760947579135452722000041659534588862839300940348880209895340111013503306467662753661180500029574747561697343859807857044957638663985640871150084768378893293740156729036008642466106402328814334449484010102300523264775707874794982398441393101592801298213307480448551129003389947744306903901758481436894144280921608383092883797245732232466296166708155183574318620066736338041998749368273973536021705773233020928204716867471407805748789285012927418959395242643563424035256190972396625764430534960857086511391908524321257855740040259308417178324740197639037917933267490007343509368936180806212930581610416124325246384441728665165899659778233179336223197533504945862961678790867127212157001334860903307587746382984196064712155984202363770023417404314271434121263298658812926713913118557274150780156036931669160901531559698242277870669816200186586182578205014671976142461526883635843823514688828274720030482029911223554550070716385877834186594877519296432409856796151498152523086298156193151501901742090144749024350200141646441128363383593965165491333270883311429176003096977714295398992739267229049770185949626306054718534587040840568791638264273749491449077278970328668301032541034811088010545772642705228152934536253932766039346693870193681503314329183550140520410144233057465382307170570521969319391432030023638349435481164807534895391498289484173920797621333338322632823280324438458387336003918221752943762041377689099693977694010639913209274888290090279257605884951540639221674340225269220114415421543195652972900427043458306468501869802709568020312443677021512437186028714225133215919929455990582978492548200322248639311835879150393490692292256896349158937121975291082082156863749509930183410281595175290616304986984445043144936903251153481579158053876066565114029374764315993205476921357355303361916413306691285413913345511769252186929818234012748119432677)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962752021863399894898354881600520,271180036964461581656322210144965106779,99063209065,23059569502703561583224357057891538744301952108,625545331550394435723434538452712268876553558189276403775490484190918999817170540541446622747422860717923848897535085,2703710616775713404783830342767,4660951431707867741037375552362983679786207954420245984436806438874201507507988634139224814372045830129556594,1032591779732568313525022217093732097732782787830190442675342692058515749744839286562557208159992244444278,5457333041331590874841691182880748135165301083884804635439646752393817697877675087675543358472104152530187514302452309170,265862475865004571503547563730488794379,244591987919657471765518364900140162368,568963797815901823854672867865088723125508228261889907887583208115890617655975242838372288551491947568462,334986226631124635565961692585094028623,212690516020814649356227553649929002326,212690516020814654078954333288272797015,4660955911744899035612835089120010735566859185594891198280204052764582256952018628714121570267459104836525401,4660955911744899035612835088779107064386853316695853450189593625789616852645901973397994630889485884756958554,568963797815958867330491034859043057158473873588614469954509690365192039912507706529970986853365843074395,568964344695422250531621919836824560012628265512883533075562850848698870892391542905393023307176598412636,4660951431708335000429170150540286408136336087046024575874980952358458954138459952265121820764440439512210781,4660951431708335000429170150747797592735836555025110199642938101334162630677671841923555458771618519807270238,4660951431707867741035386259239476123462838903477007249470671569705745556173418872967319679882843377520188767,4660951431707867741035386259417344533217586425427658701076404614271012116638226778231652176383995696627424608,566442021587299189529045808142074641060471901195557359622516419427440692927565358993755375681708579461100627793386849,4640293040843154980780466292469988576484332302524325765561602885615809180790373652032001088299067621492942055903097625954,568963797815901823854672867865088723071575170891130058649911938188390897504661092106366074950377938197859,4640293040843154980780466292469985592544913843804472833268114004690768578053468867945696445515206262535959980702844427620,4640293040843154980780466292469988576848582719816649966359001993145218975785824934354277248533782448318986609379074219365,568963797815942567064094467692059772349908613388759337403711156496405211265201056334296904059449371630950,4660951431707867741031407430514586302109461960813039641955532084338881702228248944882792798940749099681553767,4660951431707934502859934494410482694888909088109711314503045463927650681266920878377768012436392151926021480,610769278558242982471015792687428682257447122117718722243457588985825824498688386299178835903722199453842949336571241,4035078225666535759921336570110133535456281412469553598196503041306663068285366959312077854382477367320043180754794028394,492563259969059541006022530531022160089878102108099796239020233468564849186397602175826887376449262124330865370701163,492563259969059544833811516995763972832707129235133974667703486928715354532027103458781375632921494439595879182736748,566442021623999652889410941780634840933436845613543762055823219249238161649024229648409873715220574582644270025514349,4640293041143805156470054435066964099889301132011753420136520614301220451919337871634973544066076854359466705109808946542,4599945386498047025108113586667706170353020736440103963373894454688432869579337188873506826818125093715728856977946811759,76360477407054610804178405997418185543680834727413840228808790087168674855765583226308981197201352293330083487088,610769579226742025982265908047778320710845378654205109560513621073160741260528559197930652974362687643202474687438193,5003421929949126512402561373695415766752960692469279400881413238271825969497916379097911738578552894019609614681972514162,38182514128553313291812771994785738238721058189247520114788866536993603366924441882975838281026705576066205982067,67492380614500616535667727262727332645034266758812400620628834758772108344459426724718648076170438943538757606772,4035078225666535759921335735727968947487143390134548891598696613069965973573281504673671141872807294984451201500725747061,4640293040843154978540721550292184366594682453658475855568522418851744270048711901992382177549217191959812910670780931446,45284896249742786430273754320695988604362056605947099876179531127492547313949091451135109784499987900993099570042059469462903,5497680695676698848439658205049107644882613705845839953536713619065644949399192959323007516359402392314248612746342014328,4640293040843154980780466292469988576787874316934595932881250276655735567658164936355996434959784159455210791422971190649,37682752606192001394817566853367122175819842994779858047788323640108541978507588212199916631553379882548201873939222661012858,21156353386435786421039844042845359161448079052535082123015476995908699955852389096018723347785830368824814042964251371478395,4035078225666535791278583947241527146809173889473868335482406954256389557391899903541262188542409937907580615904725147004,676028851321021334838196810999802478051829571296860127059199058180832063797525073386917243744463163213598930753396093,4599945386498047025108113586679924904766247575805057449429914142144156079250551583782163506149055715984807512743430167934,4599945386498047045267183398140143034710934930545810038576052086343694233861508379696797546936303712455445244687310495103,37682752606192001229685666502081993713683464464383206597935213616747414412446858488602755170553179070043564442203302110797184,2177945402042579981707936028535229224820098,1032591779732568315020088151213618374802327691115202960009307738534977538872790018443694506853874490514821,180786691213895330036846605238414876039,13202983128245516506623520665225158532456881545,5457333041331590874840323784054986953806147858349383797726920516324461308805585605656674535352026983509639086470850518410,24015403004543193477223899436588428,265862475865004574750264601492279762328,371650791369757827897385056625077071807741124179088226504757022689680568883964942942899812639564865041727637952842061530173382041,116933333969616434252208668891460359412122296524186,23853123972658047252902511779093918,23775104501106234524201421904779871924409965983,886073739766463936135585282934099888884527057478983073,168447341846969184143998649859845823150041275571626,5120677323338031513768032312751,5003424393025470676846722118478615385860146669589720301176094522374096434363923078238777702722966734719677791814138568119,4565765888343873782737929739705,36997412993723310739679069849525691,45367528243378641100755011795153530847400076304393115396571065603891272183803427587775490414252275443884021369961996693380540,213346448285699800662161996189672775101,29856974723800044570458016686972351,26773998929515800940641452321512896,2836646320513669412425570823782266377969089,20563209102843509092641636679467527154507554244,180786690877116401986188154424785018309,38095912586685906622378602497022295357207533393722206516798185236203954751520217471593040463212025879074144174505479123344854,37682752606192001229685666502081944807411229984457619841218847301802280716554090208596807826952824567948565111756113938849239,168454522594313793689762861424449529390306854804952,204326359647132106887512751852037678365696280756629096197014136298733644733865546608189254279756479131704900993699774350979882564124290424281,4599945386498047025108113586667702687390434243694501042013487997035447201977317089230260943488398479044446935467191016922,567673334280936518371561371825669740363883826899499122771024595491173191641228285257708328986000832741705421777116640,3179077174009660196687355944417,567673334280936517004429336639947984588885490945918269650223789933467893323322048217671786234981563338408773980102116,69296061313590883423392253007806150462511871523649126261843949644330793532319495546526657852921449857767708925419,37403229519040153101328026167025136,69296061313590883423392262955060124950990218253344659535301696229897371724264095335241821509421369143401262456312,5003424393025470676846722251977805132434759135171747567984232671796757283965512014639436379576873342621825658138709302778,4565823922982366229990792109567]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 991876373319820929829235934035191865252504080491999775716797210781205110933426570292541531444235452411361908675824711431256126085338204566671861281485375381128999988357649691663878514216641452090272360399609955317374476476824939407686660820124335581731358292125738874076555509754228330132557047076896293546100209127659470459969032910201527218020252106254310418874384134207301987322688501238456019549872023827990471124132441728148354268303592576079473387818650495258862330511364686347374111908397231960350335516758379897502052805525498467317149590333782538506488044019887118310853509743172284455298263146119126053536758780543061755749427484753629541804637823088551148137372742755973835245493549927278148487589120553047460496679446487909685536606782662782471154897634384113560982322699321148405931526289713520952502244733005436768935364878674285943986292043535817866091771545432711747018918226250482337044386810996901625047789790969203640077076337747347722374111365403756997175735789606941566059849255445605846714707242531011888353068564398898623570571843717879214669927444205541401202097471089166364521499820477971721855971198404980064498410736706558866992261527712189556641035594101107276320334170127326118676291203341213078587430932616617227518726474286726451340183270734174281113020121853189370916774137992599880380772134838751491681168197554537317082056174313455914963169233225273823546635303190422160860778435051620299178810853294845062302603389284646790002491270010538275066567707460048034532459876679429391449062795375932510116873940957896352258282379388826320133233367036247718619851708271040955434116425921866515141794727294912146115439475745568988447831366758738958387492188601781525262169567178279238861481830970760098979601968338353794009947798304238363368448224855705320893616455435715131046985416036331890667068853960468884366510329062825341578655158884179774398666574356313746167359961306226522100771067652814670024919057592458307547966325712846951122856756538124101353802496216293989173179708827379273301486474548111851990505850185550608502397594156425316016823924105424167077819638309976266609118487315890485401263527024289415926466241156686528873888203925002199555206167215772708135397939019549300857360841078070372071084569382980621071409673013433262030135321994100907424166052961023157539564450931785793307906986842834455433969489991135929550039488305691609353941764229520458725445278720898772277907063737525575715100892520451279145686838912565721599544508680591000953138380925979470898249674135729122262762154667205505456613182925995974960666248319824057015133097500660543433917355238539868240296882121067385314721149597056311676553762260486844910696661822169964835564246492459370130468417755035451314301996974009992112019109584314432288315545404733157777733418976943580797395428444596634488950906179081541292862772180389975466441319711142116806772335380229324596676468491494129011310749387427363272812162606742383154868843442093208398603676419801600797451201749419211478261694366224989048969750044480596500331242466234956809129766520944598989129589254094722990841449780801754946530355134243973313005568278699913809364336191602993950676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [74556796699004270321124101234145735886000280895478808740881683363550354871873624412871843255467131204741873376815,2814904139241617774875387894919342241980001,960866084763298995719095220484887620528316991672524418,101247788222589927490035047334935830264785653693106221386997579,33103358707245695955364507380621132,24578452672959261039993295922144938588206874099268079847547030317754185033261149916159044662784750426237324522795439087746660905863192399,2814900152450046574232880324222248418615120,40891873363220765341770689896259410,40242766921588977184368063338159955,116933333969617100732574493059120497116948065427285,312791155741108742486530228184767426696081244019137128697897541557140793974876330285080555453445480251387615912238942,312791155741108742486530277076614798142206034314765944011854331832984978862130431857094123819955631553543764566974303,312791155741108742486530277073630858723747314461833650522973406792382241957346345552451339958596674571468564313775968,312791155741108742486530277076615162392623326638966741410961861242779974313412754133254358534782457598097240543567713,38182550829014212899740341070392485415593600602966204066501563205911183751827109329796301249912246048992664854370,312791456391284432074672874052138203111035521742420518929583017244256107826350034829549890829188498078192971278294883,312791155741108742486530277076615101684220444584933263659245371759371846653414755852440784536493593822279284440538981,1486468365370321746775119793369729260953446,5124467356060831217446375739004622389417150986554773959821259471051801926435906639279944737526569672192038102859945975655,38182514128550852534578176545339628177520559750626705791939603124454473737477254246491697654457315772776293965673,312791155741108742486530228184767730238095654289304448345288581483527661766160654280427216169983442520123135785803627,40288013329350044786542,107069505615490646057029528997785546517995098511407721356566386,12132547385307178685761299984929150615064682356,625545331550394435723434538452712693783498876589193011858022800551787645125401630066759923891710493467691155458203514,44715231907040337174395,676028851321021334017210140342656006984765321712273574507761262556788994826787912946998982819111457002755351512194941,20716755957739225486398402199903235889606076355367272707190652207168535880788372205123120110894186378155668148005217612040339998122286977,334986226591490000060922708293792309122,151845242107252050035289109661115792190806499022691600915270442305587226330383017817437744796960063227484266797558865991937178172958913437577,11330145295695090796410666288185233365271650186,42269215117471162128203851665416075,134831242885678234715287371766528706132179909975953,27098557114181036642074975015214994,271180037053621070811828468729099591572,40891843652658051316932061976862613,4599945386498047025108113586679927888887791243171072482120457072276580373443027039847048878545291752489178284818323054488,291121134486352030492901902649764028313,40242806535670381890522439967317914,45367528243378641100755011795053353492155898947642605774506469204687083071139724174841706299233925680324259997425309577224095,204715715834702797636837746145348460448,5486560503535783591158812091441884316251037601,167493113320513473034517695310531698594,36749247195018736312228,3111244093912904197321054299588524970747907586910041781497391608386204364515859355716764840615628273898990753144659711618896655130533,25962742176372263093368073793871782,117291929440570952916515340009386268936195962675116,3044563282901056126135378659108147058869094472637247383940638162821029897681870279978927045453032749211790232612482106246449200209838,81210161378834036192464308740282411278122293648525443882532846673719568157949235308412618213605613487,47371563053654512607152,84176427118045890822061844523424130972739972450178180140775162568760657362324535918679773465556522605771724267442,311059554472671179879322269065293733811,1104537541719606767881145787784713431365877260693381051,25962128094038233149460105430835132,1742442458415276322546730273846432054681534,4599945386498047025108113586679931867473682521464209725178442246843301177092233418628788402257106897765154385085327318976,3044700021254004640691172359169090961898807884092830631867589461058801971384763768281577757791056876068922316876462690861174547914690,11539956796952118246489083757189219493754570205950169963870538780492112382226058559169474333176132691264105910327247156907282909234307012,33103031854804450847416890883317701,3044700021254004640691172359169090962132459998576067281666392065049960935775863007319091429801452053051969629394479260449491732504518,1747805226411511062494765362158764988866506,1372134156322021818525358912709640248139723,67092360857275411147232019793269655183595722899982614530203597,348932653486757012514218377358037032911,33103031852386599208192030580416465,217632771237051438644797395,2562386379444708430228244399874930885538121173233281925328339218705994156851679291957886460431678115170815706884034633685,334985658624599976075720290191053430743,7847281165733071547641704979845629449909082296541029801948,1132574708316795968929658889488231364567006,3044563282901056132292393194288188434554175200887494733642115362208131621176125463949722351603012596482945397038204441264309093375969,14274088619338024991769347297057752874228424674,304686056654878271126118371,94535326080635813707318844833599413964423120401482900859885834674131670273356352580541158788714116081475410501786466337498815376764075876325,117293223237729331958773604885836222712803345145836,4035078225666535759921336570106059463503612440297016706819684284984560131498035086810805573483768604720516507342427234285,26123742508572972949487,1408686132440504643367843119227645896274526441222449852102339530654515017872750770949203594349991220010783852200927582233790246920176,233962301564917944400967194991364415473,877118411683607419385992169095189061104055598009443464970898612213,1372167394161502943310816401213818531258360,330042799611146500409761785,180786690877116401986188172019386982395,2703769857682865580741826781181,13168785118919215695103630405890831133770964928754761179135]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4707109386927472610915343508953120404620578327260630651862881770091936752030558292748416209925054217366620972210725511242617260734850160056484355103309036178309353192798383436462857581438546980163395898855778057520130792096299417193185782567357725838322456653438756959960595012978916612468547059910381596761722857157518027847504942747313244251183574606047654999142990508495902403575616473446089766258641366213175267008970512742404065870531415744976444498828005043130866363282199892268164897669751042778516186624099558609807675280137792866894824281896915323592087696126896263212784192569998999573901681184372971997136070161860126801126934812064664999790874110343329678307929578135383803485480968719998275324681433445903602382177902145174780337304831871657148525148226982065819563484397162562957815030775607517752970551267959722688686872098295418303743963485786986004110188848402178596546616334956487117742931725937768281019263438022204187868510220317978580966174510901807833890056071271957967751743406037125515044295223635167047024961364162544716331489270563789637625629736066535933709611438070707564317095009392607967327955130627286090866069172709808615015625783262288056624521757186804995775652187038899487821254478693649363414982654030180702394864820699334384998426498170997771637135914713171482636135421730287748783325970596920289473601121978095588914656535418555325086687993129397928011060474519192124171757999351770641142027479208568563562308149410896187064319957753899629381099472133561095295912741089392896426908865830908007376173673204956621662719340896650466348069980081065950252658897081482701987165895942677162894323094427366002643115378327116946749828740910034636095019105699309350247752890102851303898296864176965345027800315232101491201200545136894989612543281278275377697147641635771633055065505723948375750334112083541212071603498397359524112340648874760770736401254016579129094797909516851828750649811361046911478116839706175111136044035596633676049629179608229216972543490647898382111429985028517047469867699061374983960515599624974137909125414999976428722714252467520557254693557414616289030549657862604548581191592519654800240146296407588574825534595196956381087182876258906594221455066969568828455343089155254865219161297783259073841889542527925883446180221051799718293064155006053678834853392180789996608130150368092763986407611171695151137794372816853057088199937657164171180008976901846499324464727056290548413490030495670530471505397625315227168485170974037063139258297759985047241633132727271317594220558716991890341615722111990324922349004016644823268132460934335375743151628268791005917995459226032897722627986971209085288480464606173359715830529507397452329267601056740760938672449759335923020706905900574373338210291045691376790885698546308455259158853753908346442359045911527695310985623641764106273333340529898591212028700258168915049775331269118729929905861148258909740462380865269188111973062211272862020061347460037255530462622188144992278198254336301172720599677957956553195444628922253007378281435286533319423991982177144149235991253440456862627590597901620505258254856233728339549700441476285232547929738577091926062586)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [253903155390880393044806541060623802374,1952131423417455082543748780267203484218745092255010730046006616705177186559574052425838000967361140099006411782241304498083723321351,625545331550394435723434538452712268824678702210958748225730682907026817098905587411239650057745863082378766818844682,5003421930249776676894246024453682370207624580040233045187297135865809701582786154509653953848497744979339143780333887501,3307929332865723853856846684174,138253748573827632040485981406441775125,2416733410593332912086616514582,446099678294150901181554711,25963197755236404044468907309572120,610769579226742025982265883603346604697012343432856848647975688455540017269293551564245260721787090483162000486670361,1922010519275993548615007686744275989667866,492563259969059544833811516995763972832707129235214862736031268039039275468694144075375528398538360785643283230597147,16458891953818143886143477998843836195359793180,561516770812749880994642771811016947179659690922799644770405743114900288366334715961050728010102727331055819418607645,40891804031323239267053499924095007,213355130177186408995943037372896124960,14318020414761881342623731065165554527955427361,46359112196564013944103080142987410971399132995553298961234991241250739445175020365251839413184315128493811253011498364149800,167496845254153054019208851647783018538,171958756401428789473613662015093493197563584013765472328859816937365840639983836225649291515482416448448349735237209563198496811,4549891071638355204385110300131858758770991148,371650791369757828648973778599632377264913964952086759477797218019347626497850585771484307600214283993373047145136017418953531438,371650791369757828648973778599632377264913964952086759477797285422505303489092484523331963514405669096199575227834379904676372527,107069505615490646057029528997785546528875578533956164713029680,957920064176400335405481564922562188691585974896369713,11539956796952613977944194925976488721068747112716459695763405287409899052214537224446571794974531661478324277658064677387922871878262834,26773860280231843699908432648839220,14318020414759203727827894992865140775942463541,16458891953820091007365321505732923084446474294,234620424716309014562779574406723248183,2009142084206554078047524597867788462301240,315254232085284388378722722779879164120143795342748014814336530279053812422959819359303852612796831000712293027782713,14317862480538446400941813670589425821788774458,22636060504625674927611778955550780,200727545178449032575235703445299699777,3000304813925093624637579391984121420566895342816648547584036729810269515217816732983384087593525419374692443962683274954197239439427,4610032300084323993865490612390021810417110222877926365953858994548711945821858138651877857374876122961465898319267078217,212690516020836410021016654571138719822,2562386379444708441427789097548699511562943088193802881618046991629169972513923955444042497840146983792103302828688253008,66263839466624786079827,552897581957288587299824839215303818321956326678056805517612956867398358204326362013162198126108968994541008201031765,233962301564917944991317063940373487703,36347989618887069809970804823990361,74707103424301795080203001835436053696142032371130434217846537856809478978311672614541370006053123141444466483290,44542310872472918786137769783337051,27098557114181479363932744042618973,24015393153007870083274670648598623,311059148824475478297567515156626940000,271182714549587963953205421798855549025,38182550829014212899740344054331903874313453535251465424639997778437313690000627220055248929541060224876175007846,2727403084962364701915673881366354912489885886415628907795750871248656306146484337,6794624082068899688024753666735433501049681592151480514940812948938867,1742442458415266419026415990804232861687925,40891843652659379212262995627090038,35339273541604490807566324430217932508003237424806448085807211201796612219,212686783750385253642010752775200612478,3169243775968500065764688535680,25962742157029449853411226125115521,3169243775968500050368572727428,233962301555014424677034017337763700869,27098557094836157474870455781859463,27423036036831769076487460338376841,25513157709174282682218376104739414928141933905928956340707471,25962742157029449979536206826610833,1023760714721786984253413973165685942459725090321014930,25962752060549764190503218990456980,555406624712464991541471901739480915222679,3050580465614672569824460447898,25962742157029449853411226125377691,167499604147192101635728553459038298269,2341300876746955265890076960502016124559519,11539962343646423348324343370978166597469092715794923703005278226527307677748529252241813386387096202843574233114122942083606420650041508,33103358709663842742498945082859700,25962742157029449979516414812233921,38182532481025285446427639976238079322740638883343534374159671651388097932265858461593058580809278822007632404675,29856964820279729855037263354241220,312791306084559134549346240219107774113540182279385953576143301353622801952256219615085130608155394626601687200145605,28559851264042208053669874430386376,25963197756447100751516811624718601,4660953672000156857808621617237144615533000580262074638187728422232195476692364814993527362692728467384017162,14274088619337862504664399796668290998189957390,200727544703059504717698561060331888911,116933601584033243986783655093547179947382937166097,112543654968936352920353586962009383450412436824436,4660953672000156857808621617237144615533000580262074638187732076075589788059622628629083021381909462655279580,25962603507745049944881226211434973,2562386379444708461586858909041490323228154327457609024576284690238313975420664726979646869686279468584629364479592866295,65841685592674485479061463209818278285758373872909902762042605364404364700768452410232498837518333985750600950271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 249764722697570289975590214691971083062621025656621176609951463431653471161012111819793432255009957343347303837668184506010536745288401894804288421422562659714949779803400112841815121007976652248978908672926411091469352182032108217983444966877880031402196121614360732522503767789129862553366632317497721088971406942152904027113433822711714472313884259944603648447111336185569411081315721356716551436931917413945771222132195071056443277067329373621595140205529556570231170531195824825444184607677835481344423650915065447924744942661640604384798456918015774329345374753443293098356581560076106090451986243265174903867492407648629590003063628660256446673853972322666726535205894345943491728541476402857896044938622160892019727329967139782764653745053636179334813919094944334735396113841897573142345194194157731023948144347301508078434245307171016672638565158980339046571312120843130764331225371685020046593883762521530561367266487110183614296099344618039748664940338687197583459766603867903314638653468481698093824285724203768461223385620393747296145990550416415979674857269281209664276999854968867184509202116512932892603930349906486511492766796301225708331971488282851567673031279801563292788730530323769750304023244770124203303763519800256904016066090962228553417474358153112100678600291379891008109333965580203901809685669275179991414319311179191283759526197771532752222376313712659412731086476732682329045632829155176682534605509838220002599659464155125609822811925525831569264285683466217746278045249564463151263131582274142651575654143361597181211163663986982809064147699239429367915265201891927330752957850660380803433546574208268247341605324520045149998460858799059908437826011785818432445295266623448434546200350930106207774870564499833943622343785869844181068877393468225096958281273178898499398045858543306253418062559738482920012017903564096662820546125900815497584151558862941354153197805585591186621449138796927648092369781109478345616970263750746966611594552119935151214238460681210799664238466871418322991739591831592255444151588830104378550997037591910295458258826406813470502750023915016935896406445609346077131350123975772747101819924398136723682876864264110336477031186012802264848842874146559357788402754193789486659582788524601868147584445018805927468693820193477945647058218458721836201061231343034683881858695791107311607176681424036607569062330345305984434741594592496655561616033439185445203419886076330234864173638622168250245116724409919676157078087322275334268920751822652762532417278666936315598465462388606191932393799484723096792881276910023838829581682687085911651043065479778051458747931172828394209645969982060090706310729848155166200139874986893830486080420210499997571229923046120822451547055243837597272983386071483416291058547658736016412378656424046421188783170304836796061042278124427612115242989156847850813076603681693290072436845558512372602692106649376606047879994806231658987623848885571813358643902729035778414479369141494261866625434077192538128760222918395304709139736273508166410522910864312311714996995724101148973197698173127161861902369201964376196506391956373235044370221497542915487621245284032528193438387346452780211397281018020657016812310815740999535940325330990402652)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [690804603644669263721581071237174329518623949302331723865551858612469523182799756531702392949822067131016297597477533,36348613611995264102502930590769822,297767274247393117280808023722584187551,568964071289081647681716506010393629825828772762617864776199728295640790128709592123192961139750601859744,334986226591490000060616461312054796961,233962301564917945434038917296322028195,244591987919674398055284683396248674981,3307929335227231365466130162343,568964071289081647681716594950478850314512638111552983836931062250853031724661674152264944214786145624756,40641473009621571032888588079564367647874733614913221836709971304481137466,568964071289081647681716580129091427938039623894466902724878857032294994522669477101694191201905551713115,4660953672000156857808621617237144615533000580262074638187733537800245471946883924362134162427672660763845471,4660953672000156935217483784089246964610695511821804536081658508412124999289068103534303335132959080968201128,568964071289081647681716513432848027243911059917579537720643933548783827113704590374125802643942879110060,312791306084559134549346240229055028088028660515930353663392949839746476074915314549203696131093833965038094484874231,10986071515088005835530715107233344759133334125996386264060,2193792413587713605191449983224710854012240337484609182892906628210464667237360639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 379248048353301455179312406409274949782045436263995584813645811224011259105229422769871333248096903532119126773753333225681558299709839019491665858365004294796802273211301940649073633794969578093063117147002230514042013346721840443639330098616424591817148645965180975758926191429433816925115139608057427251151211048230750503337914236496729441782501273102759858787240549185109180039717124304315148947232907426069498449698272731320519341084415733643207896633516981482330005548039645849988796156657527313214506470094791742611090747407351829412658013975533039166032586951694750170591208081480769914670857595542309739845046215223578557398691095725600873811864229255732698125203133671426145136910992971468558717525345623647837128405080324348264327065684520457688792707416750830472215297526692430148238399950637863709691268014037152015054770443351121699231785365016893384899455343684057117406953177592436095630763669895164946252298646723327272557373564476209840377179500115984542986922139156546347288883868243217844937353631478651111876313120366719387238929374229278494040208426494742527954572552398459780085375927681165975591538345821323937344277900339857118578803278595191724853274205080463783386695343171038594639681100579721056041416537049877833803496713777359579934878696076140963359653541054252133051961487853380778324154288104644910777673281656414209952519899710457398111280929752195541364957064908016263223962474640969325098037316648647214143609688547233074035033326739152765810959207782045075595508307934562739982590701378673641493840808131436485689268427598529510268948038274726613932074190981027986196967947553922426602670778326977489919927702221716704497926237524322895974750986069938414543070698964074338343023970460184536822294975080270781345331096473536581895648878881987398690300448339574215412736993219383845479990852681687091291521835868494354160213430347851107519086697629785563115625916756239306714781866385181792650867267548260563687559141714600080860910430027491198165307767640194335089321265754534126523673154621931799321320807485086500555326247682563199638217522974456714132035732439114261799448401744376743517669011006401268149612249857289368681639529171886594845278487403929663403765945549541946299420386428078327420753249408032509827526540292557695459512972708558784995019996176282215514094009777094994487631012354357090617344092068541222677097383422448586765121088424066842626498354143629010528204374415096957148760383982493953667891511392205583826815560821741850543603743045577808207128123893535072551288757128335741575643985230941623576880052306935479305808690996735725209759011100347171193827347958790792416065994345305411826783338936097318183199455128803735046398715570257297490307367051286902416446298572829666036685044574886396226642795135495272525611741408877648405074270886840123917036076343678591336769)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69453621983530474570522034425096878640845426622958103391345268819215826342886159076069046669541483690,22068687892321207279888501615797420,904032306555553959090758237076506007704358698726204590,7358112523893965298823787972686851612271569373989909396756095784611509912761887288448548420811156411713168560,200727544703063131495139386151300015282,25962742176372262967249692041454772,24942182574112806016542083966313193159875034186488468536259292866429322917838082688019643465099539243852362801684617092782113238928172214,29856974723799896870402433857529015,492563259969059541006022530539476655108844475024741294457516187750272603749952513372314774983632973573543932754764984,334986226631124635123293915403310081210,24760944246886904832445656645605466000392015114274478500856283034955620480711396021786907351859504626903223911074407145274951335818667196,204715715834702797636837746147764380861,2221506864030051546098453189045745735181502,123225023679,610769278558242982470815523530957967738091713889067148453463262441164374114665177299842638459999643435545201356154048,4660951431707867741037375552185115270031460432469594532831073394308934947043180728874892317870893511022322882,46359112196564013944103080142987410971399132995553298961261951187917890084969687380338859043857952272916351825492601974400195,312791155741088583961929295905162931859432085712311010047492862111515484121939522231354613732119075465798214987392197,233962301564954213651331188545892689094,312791155741088583961929295905162931859432085712311010045684934206087963193144518896474741825473691471720490649887943,312791155741088583961929295905162931859432085712311010044680548834690893899199842576475198900578128020075578896000200,312791155741088583961929295905162931859432085712311010045684934206087963193144518896474741825473986781775050481706185,312791155741088583961929295905162931859432085712311010045684934206087963193144513579319330152858345220392198216983754,312791155741088583961929295905162931859432085712311010044680548834690893899199847228935483042320931137804552183588043,38182514128550852534415197254048209455497080775428590093344793558922228259179004074931244170164589344794152641740,38182514128550852534415197254048209455497080775428590093344793558922228259185650214890356872754541979411440313549,312791155741088583961929295905162931859432085712311010047492837591586830267717788497802278367211426396710537707758798,184143587934341393301872120610048167517424360876561795008268433376886140155595461515355354260197400576711808066019945340781831375,312791155741088583961929295905162931859432085712311010045684934206087963193144518232266421840486172623822145693263056,3228125138764376825653860894299670005843991674027198696524461665664438473743400560408996371761471308469052591479374062801,24957425206979715608114619276869395184163740088786368443374906360847668789011130008834289948711190669987454179825827956499666,38182514128550852534415197254048209455497080775428590093467399195079097069475650009571090216023782302198037325011,38182514128550852534415197254048209455497080775428590093467399195079097069475649198274708488399152605298067350740,312791155741088583961929295905162931859432085712311010045684934206087963193144518231860743933015755019816960509715669,312791155741088583961929295905162931859432085712311010045684934206087963193144524878649759964912268302473133784409302,312791155741088583961929295905162931859432085712311010044680548834690893899183509022862993854330557837316749915170008,38182514128550852534415197254048209455497080775428590093344793558922228259179004074911432291766547333837721019609,312791155741088583961929295905162931859432085712311010044680548834690893899199842576475198900576799818473473984013530,38182514128550852534415197254048209455497080775428590093467399195079097069475649035936196240459987791569659995355,360820050377098394852156813496118686706116644619398279058505893774444970915542807802318647957294427281241314766869900247756285148,312791155741088583961929295905162931859432085712311010045684934206087963193144518896474741825472363270118385737901277,394058244478073342975324816198690186260252889785429895269576401441652296812041581764152154406064896576207317624792286,216635810912319692437556661830474929667063642469423609626037370594288271170813439106011121889698713607482571851602396994747868383,312791155741088583961929295905162931859432085712311010045484066950555589408701773634932096500158416097497641545475296,2955837852689190050628868616160204281496507552722110702047279729633555892143141400958376978142671451582276198795078420766852603028705,3228125138764376825653860894299670005843991673122241702048369880610015615484244637811934448894489677676662427297379362018,312791155741088583961929295905162931859432085712311010045684934206087963193144516902632748148098553914407796122690787,16718799163071316607328376517836141804722054036172616180698982316161048405856233990361080284570028785306388095787071916616105979512202468,200727545010089185166370624409654502629,2562385147830997679816124792055094737792467646155251794309061526417534845926928566119256995693517047035852025234481849574,69453588600581910461545593937956004694467242386453465257077209307841499539424059597525030535772087527,568963797815901823855887250849131463933099508016427699234335935193395351977700585172168388734217898534122,26444801136757774955756428446102896687873979786217404023180260872502649184298380761573693656921651662742777772428520583177452,29856974740725743986936139547649261,9321347339181466525010233219956230874786595486180036851430336135118359487437184727358584796549489022499661068,28272977359450284045549553358113294901220833482004686014469253349989950751,233962301564954216012694591572492166434,2955837852689190050628868616160204281496507552722110702047280281800253201740126681516594765534019353737045490762184761813125956740387,774433391252485403087384330834353492342981395873667382725464485339315137954643473526801596157229211913783071252211597920219880245854429308364069,568963797815958867330491034859043057158473873588614469954509690365192039912507706529970986853365843076390,25962752060549764136460023461881127,2562385147830997679816124792055094738581706530015743536684798657056320901680016863689178997273606589076706336321285760430,171958756401431252399651087723261225965648505108666067344943364580607920411908928726481732583028204558747197398370594882221876655,3169263123504034410500541162928,575683852328296256066370074203290652060110969763958980192948956870628158634420745034671394624417598383537,95714720121312656678901772282172548532,20991079307324637737416456467243127213951809326363447979117967796211068439523892495620579621469361473325377025807397551187423,413056397454079719076692863347062336597116984565419623299821348329,1408687486448463317769548688444536926557568916742430712275168084788919493134015612310299486857475214874570304321785029650436914783738,284195372250522926872219018964181182107370399271009044131354190022132075185314450348638858748715191396513667322718939934349889993283473623253660198898554147585408375970384429819391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1815014282202029489877942229300288662868445233286499917903192339428671001405799551553048280850703890910080529193036727964552640609150177523300629896425341609584838854213278775244065327104894352763850915240129591603194431466414877841851121483898251085298123938785163963718004490537763278405936465729026524363101533798834313515949217074499369926945356666081356974097691363433004837893042519788517424798644288003058973126680492463964936546145603944056636452195803759130444709930225754267869626306677034151747835225395560949273177730028002394639640892590547755181394695437857398545198107677294433165238625986278216364728153670774150552308566512502985699161344436135140350905154766765569369194843020752552860278575838808191709060927015386809899153674332448199467470600940372935569942896803969337044434163174704345840757596073281448493602617454533687715380915119207185344327593425721596676765536007730865623085161047862129186049262112324300688673557117424128077556482009228045837411634036612331688716918298382739751942403660713661686966421531367523373842328602574212051837907409518401543823837796429744347972146902904182091054397190448643044698736673734430155220035981609157506000200721851182661914449174513258715039242714624205651345443547439749160375665890303618102618746844186438274213085125287662220507467277708341811930208729473151171119571712674080726004531943033450710227109616959281050219188873535831848371359844448302973572988653877101485767534308744075487013168268441372889581878116103150164626642910150300102727363441434576024701082142745831572108145705511144341386334459024342881401872531792351524909133041457328904700973370632839704820640533643742362421656674364769703575877994506734503513261722375009422346802079034901046242298928703816125242293297007837406134446405521671373869530396587611103094402132450395068975905851094669058944191192031425049597785161865190543787879735250448005553246831398870764898261298922605803900807002824347661873853918879296331886038620925069309873569526608803600121787442464837222483368681766467748241865746685698650983537676359255167653661615981372618365138515613492570241135180877724748584729476240393008928032250105787439614919844781919029661554368605083350796303714665055356370880952692582072968117043109873301933322330306379367112464440597530056139496412821942284694420098941058258371502816403333025092370967306812972124767588678624748402078892019874655144560960750300712671242894409105362904200605720230289783908167107106458952582201183891210302295987905849094173195250918954659561363322195534347841217823059768605714695492595346787570606342158241987823185327208234855311406822138419816943576189184762889604881306132207285063900534013627171019012173635789644945846782603429783701581910716526486543520733997648357747719191284009188676829059645955520720770566176260252708240206375084030103478266182360118554440199521739069748197541422550547335170746658812481531096039263088829062697298576966004155143011511273931039966722277767952650676132649568751360033430007435710049808627145924810761392812460496)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25962603507745050016921226989839930,11539956796951374457588558358465932195529064474607518057904608329226302176038078569275164546925264774468288887325102059844432476846007874,568963797815901823854672867865088723112011799079198791020119034320486290993390424598529205807530182289017,334986307721145343909444280301251208826,40891873363220765035453339414570619,4912455596463784758249345558140,4446855936462437481309920536189,4660951431707867741037375552185115270031460432469594532831073394308934947043180728874892317870893511022323326,69453588600578926522127135218103072400978361461412862520172425221536856755562700640542955335518889599,552897581957288588666956731789110531659798497957385344766837627144781958278511526713308907094205308370428003031819915,1344043685027425828068081483323439721341029977859040911,568963797815975158644886902781391039975590161924579031890477372041561016708513178648089911368010797524624,568963797815901823857587263986478045387830207789931251622274503800262420482702285637538966138339582912151,670519418897289239574988980171868136772216545452598941,426756865306419822975887007,898207095201900060891575680259625440897196123803996345680463988176167482016500421836403242018309218084512,4660951431707867741017480133550806819733600658056796496036820244498455339417501998029487114902641670575204001,492563259969059541006022559048033069817161204215274033798236765647251243989080032591849350479987514198089732433487522,2743953286623081465093376049549105279407268179603841826442903777489933598304340022650835197009481220752915749255405217443,60127351070441838968971132445771969339930069365382701938546578290806489253702777173074791142013407345149017695908,334955235183481624156906256048474765552645041455547097954456027525626659949260256671244530884946438080189908381705893,67798660243220823129543466655934424742,334955235183481624156906256048474765552645041455547097954456027567531566403855907343480871063217746325527180022490791,29857420399139886651762124353087144,22478465324016283362044936597906270448904340927314672242220267745197536037309153465555643928068271529168907783486663072786089,4035078225666535759921336803733715589305821674424500570783522330874475420575281510233557621219986243653190337578368345770,22478465324016283362044936597906270448904340927314672242220267745197536037309153465555643928068271523122950447782616073610923,22478465324016283362044936597906270448904340927314672242220267745197536037309153465555643928068271529168907783491062193039020,2743953286623081465093376049549105279407268179603841826442903777489933598304340022650835359308383012293819742623820261037,2743953286623081465093376049549105279407268179603841826442903777489933598304340022650835359308383011555787836894713325230,4035078225666535759921335735727968947487143387421113579271742167644596660557742185388286831991018742727531209802400245423,2743953286623081465093376049549105279407268179603841826442903777489933597938830787052896064830230146133388539417810020016,334955235183481624156906256048474765552645041455547097954456027525626659904642430060167976663845715479631658947290801,38483182627598191940762051120590718276384740642402256909795607937030524958162346596347594098862719836403282323122,492563259969059541006022530531022160089878102107978476479018055589488847618506013837795520226547829548165899124582067,60127351070441838501711734683962666026596448011219613040738442799031383938074185319067691115910135745048127579828,395289557171710670450708536201819674191673392213447313164751851800877921367247533808896071866638980460408553190041269,2743953286623081465093376049549105279407268179603841826442903777489933597938830787052896064830230146133514653400710620854,3307929335227231365467203905207,28559851265248772581945684221503160,25962742157029449907472015451137721,669741501052793603087434263608826733373114,40891873363218994148022263297615547,29856964820279729855037263085741756,4035078225666535759921336803733715589305821674424721480586512963216952922096904549087297403981384541104100500560750421693,28559851265248772635984466669250238,30994037522090575153813840025560767,492563259969059541006022530531022160089878102108059356319019507508872848663767072729816431659815451265609209955329728,28559851264042208053661078337365697,22478465324016283362044936597906270448904340927314672242220267746201921405712336610761151643090503000086890633059072942909122,30411318517638058633253197545557016937386022684536540039388670601157576943319043601677629921152676804938110045952762290742979,46359112196564013999182886670946869792602223784195441109976911285099645983611846478339126849371112143173928542070930178942660,26444801136757774955756428446102896687873979793630811721928389965123079976905937390870498277551082785515425500978600420157126,200727545010089185018760643022959126215,204452714701770815012043950115390125028639298619962051452289661164679332023754261260935315157821664876384598906571996909818455752,24957606775118507691899896254320083621660070632319586358922077778891519980526033596115540681424049433939848123663948181513929,20991059131031532993055937595706823814868199238774742322910171627524306542477777933650177010060252156436753106726795509606090,46359112196564013999182886670946869792602223784195441110003871231766796623406513493426146480044749287596469114552033789191883,13720589425351938183812415810316500207489950796142420996072709359706546891456455816419952702916427200860813746649655166009943773795165900,360820050377098394852156813496118686706116644619398279058505826371283678240129565546676860878469262074136293727008374500607764173,204452714701770815012043950115390125028639298619962051452289661164679331680469267219378509252256440695553829534322121682976876238,13720589425351938183812415810316500207489950796142420996072709359706546891457661069043888259846075444533107151692051073103382800012256977,829421885018176231448334187833250445959690543246081858101511464658,2332246036804215900374415359562191453559487294068923375087175944218323,562748083506387206282408469053351574445223117749709174806152236070461119501697815897837228147574022888511877140293332,5467049107285401552826802382549,184143587934341393301872120610048167517424360876561795008268433391696685556854719077895282405612476666271831414773455174603220694,337644682622688423273093164504631355095,76360514105272211387500395981534822549490175726000859408142577512004889332189824821566722924084946783717751367385,1005714842826434664493398992072431953459466905233011690893746864255676197901011646547799873332566164613058,552897581957288587299824839202373414175301873981962947172461313745197164253421278775049442413785393812852401426769870,3228125138764376825653860894299670005843991673122241702048371688537921043005173432809288776479690179119148614179147065295,1005714842826434662998332909726910766395323041863374648256542822846950247290677355217986678240732959057891,67494472287478144223064120540727026027710041749523154346137048842308634848402927212710428320339816737288478631922,4529336991394108118359709546787874971688386490059142477740484206493884389959119638288614500228956474677915609943116982261,2562385147830997679816124792055094737792467646155251794286023056053787802822646523800058380610083667669492935604205365238,4529477361492139683637995728647256450818053423203071429865920136119883544316768759929980895274082796556780994609643890682,371666904639260296898005796279075735777623100174524514787878821225598251957579104423400893785082559835479713470705159154931181567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6803995683923511919829096563731692456093133133017040632255599767247782507480211602748962095030453364145018562410196425336526317062539766353790415594406406164440855632336449937128748381304384742231767409978387025411406088483347220246448092888179475421060256639154173209346109940551884058215800370131946560375211727456001343869636646245846310929799454751220595831884248301810521840814745104268965955368064780194093834562368152721407921641808525414539383186691269750668201542848852172442876188437747628933060643976506303806125240445294740337964780248396381361542205244269954683598287881683344850975144111206266286193969554148715326652137607416592832270653624329194781374123181525751140914079970203944271409938602118159092522731616476659067035591671873068262469127674056563653430741942003506212539278961758413112677360991066329828811978942747317227857698543198387588540041006524975069207484246717189048353144818452404122283165007959117772950734814099140556679430629855375924300443222732819133247358699369147781504822515834599847031240961840102401170605299255104568105790677996895607260981634196571506411234856977304292420641194386803876002775325547205752208245925234436902867553195624767385342201096398635808786662549464156352624572760740029508412482299332586499294518698866641592336782944072584051717545926808352140047088151174588422666323465814055519338812143918518428047986101783714160805066329104534500837450755334540732356168829131327407515993891479558846860456793418965086371099915501885806779788069861765885915669766270532437733284898618911375443950192735205927681419813684267237823560595525680125589391751526665457967102552442364974048943624153612465741247665368123196768335195860858448900777461366777941125877862885330292322267658159099355176846749402376284363604029184743762502508031312865777344016090721221532544244585801765091794903366288614321466346619772661840952103349290308900660708018567771030040008984390495425425769494864463512594606345630052760840679790982555074367794008942442105858291410328992555789498307453744546355625575411806049332288296065290552859525966271520370953264523181471464791637118880422142974486226128266020133487069457547597094357646535890615908057772453078204459351224308559948072846787135759999373775434792768684048244043249779892896325780373489899256782021281593463298418470102065073662778457426422117532282251849683200156651855290730142347874246627468766450573793305157637712876279418778542506327313250186516872428576752495921365587739962623031569925147570764293165899095993539448759060581594978792816174840652118680754735766816860909716863881250498333848060687199655890878501275970555715157823466262465716153722268479356693400020210419644135134371240783652263094890575664988355018719856533924914501337323268477109345802030844795980523702766243001316952333201386868896550196046751989651937463016388578600157610137618348283144642796122239025459652511535535782613653347252957863360049817971796019242500553828917391276590858809850403230561515666563008867258701107433070950724045089530095874366529968869167674537816973292090041412602400134168884115987023150457943825527701523988407813040089188148084230885)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [204715715824816203021845010916611598633,568963797815975158644887139923589797999158389397956329683312655538489611940388331457221959574100300114218,37159741609703309695206128017844524,76360514105272211387500395981109915604171775809392776875826216643359581101100299508265578636452197016411190700333,122767925149711262755541851055517217219832512835496480174622488195508675142737377849659368577043638598,48253119771937337701502506860573690697225755885430580220306622534286855635650333716906258772783078669483465877835,575683852328296263029077738880454851171192863738049703733641974562306917511912833236164046776272049776988,3238212052651304008180317072025289743578446759396284121318874844821032678723489816777334253037530751900364920274469104006,5890273409660319600678945135510865839081753705213216077189391989642355082094833827437911043721605930341738907,395289557171710670450708536201819674191673392213447313164751851842784654832808658830819223346589984896369175403014563,671103600546472026303860613911105668709014467962907791800768958700393863268375733038794989831544864840218416404081074,48253119771937337701502527750638797825249338055969489311985096993464312741596993924175060901453553153665845537252,26527433132856556122372095678995558712870636739397949953433197173314120301556103281811492959307756461450727971215760431360511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1288412107780822863814055922663156595467407975184616086050667751611947024405210724301262062833664508713148625729015789500197530267103320122862675389362261189428677316932633691935130813960248833776450182024426336362397178903140076876877562775934894264441730959060911943842400165467917230924261291357666881891447172101350347009797105572036435761740143674841958895286314297331572957275153707201226027699713822541107355624030443551969076000679177019648419162415763322933786957725566131969038814934254057335437502471142543916285317948054008073591600695280768416410094267833270635373381368417285319296466104716637831194397051969268600468380392277751992126345263719005649639624821947679900380239487662076345103389925044084957544084022565157351097504413259575136844617874677936062159719032331226155279424396503619239922771413943102929121582961710214735321223953754244046186302518255833656305293936516917717757624803917900273242909683182801133907842518885131500452023190996904528850739287230624182459384911791482246408559667748638968663928770030750893795438268528304834007918714720794775726572980483655664003398409195531589752815869077674933788842238992429046069560892529699216832949604036385007621036067184430140936285266730300368897933417199107481996340024871642337039261639448601875534473846671273920453763102349640115671824081705330120440510508999104094284437258946435017278750682851179568258400759064140221223957654517683132629981944005903529643840206424233820867462681542248909696825463707726877986123066179754389191722300472210670996530210798828304385962673871069439662860862133514423732489472257991159705579203591312521032498614537334046254358822307458363239599249317553570935771618859318028899054341628413274745741188834180413079119317130909904430032822966730346500679971665414508318885859102702439433963683599121417260433866786645280360395175328623326260696605940545346502751808707044820013182639766662191880922431165517344450531601587565914086409684267806048692181937939748425049816983902616601560631656555669509226376714301660623897999647975035763544709614983362052017888111330463227795518694281927737881837401430200646890055586817749302016626174755105590821994324090308207295555180841185415815264133301617085479796329928435078425648525055837792294437565270928570601740919346848166394834444103889886035432392128444967123552197831048379981314024956961385030053391401043912316562833146303526293206152769205642610355433489631431134737989434655847067186624836340408255382500563890614097049953627136125557750825797552473017557109134586006409457646279742520403811126073413726207007283310108970051743457172381287893537526486501175842365724507904728270310164043241631434467802655821970890108825999134688881833807446588573760964450944124737686318589213218859819609541691636708445489439788515197445)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [75759250501384472633430338374173739640628347516588795897483376845965577018224702866512290881144560994089489771087,29856964820279730287382827313310295,620619780107341599813061331961729205515763340414121221446958634350539715045878038301429295931507412376054901319510749,315254232085284388378722722779879164120143795342559288605045620220154060457265943317279688933127456144694615663028958,82973973315665688609879999692552985872814894188907797703903369474626266824610178784967900635675027607144353606367,42269215117471162128214846781696736,38483182627598191473482277526216243873749286166420212629705778222401909650479489143684254406602839293874690697953,315254232085284384550766817494763712669609522311242825134527480973630569854183182397416341947715215783797056474295010,2582562669242649678239881768908954201416131276604545659824883447175855408443822182895672183633465662747758235567156996836,38483182627598191473482277525669808962261110359332057100067339081699911852763926095363393964080760412138350160615,315254232085284384550766817493768762647364845045576492965202355078044468573910606047134222299714589709470986112445162,38182514128550852534496692619852206726930881852919621616007844078694401932921155820092260635264583017962189990636,38182514128550852534496692619427233073608395012314157193040404023097361276107864819103489891404714313716972235503,38483182627598191473482277526094767782435488593595689392184983842527938348806581615637227928711145724526989519600,610769278558242982470815523530958392570930095177101391464910148396472758396803476639145978619034422420248104947264241,82973973315665688609879999692552985872814894188907797703903369474626266824610178784967900635675027607144353606387,612000591251880305297757281400746949708489310773789138390435726380951511234569595891584952367575016688333101488777973,310050951974007304256550718240357022967567138450640297021733932961195780197639261409950085711060441745065533805037515018751552246,41731720415032274118442014897894968957539796220610471370047526349496386051392612341341080301451838197624417486176424007150331,625545331550389955686703629281864795258315983654124792986476249971012644303879751655818544933279998379165475307367164,620619780107341599813061331961231882279353553771965839198811813510439258895080690583988831954614252879042367943977725,38182514128554680323515753916540029509306437697903407953969643852975239838866236395605125545157256875413547887358,568963797815901823855887132266271398691469614233320417949500190801067035977764109041954899633421166947072,289791906777763158809924283651164089089,4536115777825301100790985239298,568963797815901823855644357952053558293342518409730434922796813464281685729575320418668013647044871826179,4660951431708468499618915450313344935584841286822840360804328200380953621923580965162462258638901799649651460,53062934981458148152220163122798252929291153745594819315515154443984819719085051809119914321474994896902274788106,38182514128550852534415197254048209455497080775428590093344793558922228259185650458299083993349243559249010862893,60127351070441838501711734684994708875591366580145577178738437218185162571320634439732716458583928646563394595630,334985658634514376574805911455626177329,312791155741088583961929295905162931859432990669305486137469866023310065480256831940615736445507897519092702713588530,575683852328296265018370684519601419792721856325333064135466577751697787273768740808802034826405551909683,568963797815975166602241129206453057656274637494827922304395922639283433678886402939326075622215563455284,4660951431708335000429169179287369686781101074673311556194032336386385361291694282342420737918866432154774326,5084119701715686570271008768652115243238759049055115503699032306255752948723795953099763017650655264716527343141776370488,312791155741088583961929295905162931859432085712311010047492739505879327253129232232858195389967776438984814557768505,2562385147830997679816124792055094737792475059562950542438153142462956056414263967256194803865892763971205167989490035514,38182514128550852534415197254048209455497080775428590093344793558922228259185650458378312155863507896842554813243,38182514128550852534415197254048209455497191243811704850765364504798591977570414055231136140766402561348527565628,312791155741088583961929295905162931859432085712311010047492739505879327253129232232858195389967776348893030532623165,5406898473400205948176042695677211274809680935821899040999240721535396844326454210203957023856932280920824668975762877246,5366550819055098001462668958614664214273279282808942423611261669089449225232441066537868815211930127304638681913688697663,661253098997373405133592056877789067375949871713273705486600643483557440706196737929756923480874865547453609426398016,636626845124626855625917656815199308747775034669232801319132960105903864599010981297623007071571793271949466932456258,312791155741088583961929295905162931859432990669305486137469866023310065480256831940372347533891445390789168513264451,5084119701715686570271008768652113752301114900771241171187773329422348734587430022140115619912045503767958726377807653700,2562385147830997679816124792055094737792467646155251794290960172817979449968086134122768890992703100077525152152544193349,312791155741088583961929295905162931859432990669305486137469988628946222349067121939680161299019174173626513439697734,38483182627598191473482277525851911927065452665175455281784289922701227022223989988493556075990188171803467295559,79967838809715181610922052839616897914905537408723569268155980982411716643882159739422068493026125255413061495624,2562385147830997679816124792055094737792467646155251794290960172817979449968086134122768890992703100077525152152544193353,2562385147830997679816124792055094737792475059562950542438153142462956056414263967255530271066966990209333039475521071946,620619780107341603640916986545377234481522528065004728399973166259966831028368403481908451423670321083268321262021451,625545331550389955686703629281867162945325694137165736955457299173311040946861558053940425388176558295102903814302540,4660951431707867741017480133550806818297983493094310314129003119985623566795123337054398645151667682550065997,5003424393025470676846722118478615387377856741641071137831924137079970580178303421248261703700945179828196764630707710798,5124467356060794516987663682187239944608443962747293389390459892775901153210796267930156430543906353344244174477808741199,4660951431707867741027428055436314384089578416843892163788701613924826447319437771506987957732258401115810640,656327848222824095232057176865271115650314904304465524653107106808026725484759586603330140199014251218462367929183057,312791155741088583961929295905162931859432990669305486137469866023310065480256831940128948711499943145875769489730386,7692762861369857343527343537096304855810499016615362802703576758719201870960828759963665992102831897175186883809223696769291114682610691368407903059,25453217183572402387599089365007834442449452179490723650511649789126890471606115148899596969164879779645218062238500618611540,3712296990905672186214345739050234732280811509277721110704120317889292472133331156802347280140487859999206213116934335317,312791155741088583961929295905162931859432085712311010047492739505879327253129232232533587704626521164821865800248150,312791155741088583961929295905162931859432085712311010047492739505879327253129232232858106258284947891605021820824407,312791155741088583961929295905162931859432990669305486137469866023310065480256831940047799269672075814879414913706840,38182514128550852534415197254048209455497191243811704850765364504798591977570414055161799408717767179717138557785,38483182627598191473482277525791203524183398631709222097196054956868651808503610628454436938185847412890804530010,620619780107341603640750100324540224621495438237627877092802825812154636529016383757240084877017885562014960476859227,5366550819055098001462668958614664214273279282808942423611261669261109678627644213163690509380368992861448760875154516828,651402597448274785330522296852753163924679936895657343819613570132496010263322435276903356917153636763361539430394717,38182514128550852534415197254048209455497080775428590093688078552963785065079251981500551451090551768955991731038,38182514128550852534415197254048209455497080775428590093344793558922228259185650377228869119070357285858804083551,453161253772665061793743376348905606967872498691128065271499062227378764157283001283245483244793109051758821622524768,38483182627598191473482277525791203524183398631709222097196054956868651808503610628454436938185847412890804530017,4660951431708335000429169179279958993069912838166203013153476310283776082273093286243895452542359991857818466,620620080775840645785035250079603911505929509655588094182062740525269704626447835109584596896903436442589989534018403,74556796699004270321124101234145587660365370900902886523602239854610200042429234008950973024112136078183953967972,3061200655156321286937381337861056428724471282635051949555452250497853007600484927389662809109213890062651038117158497912988945722213,620620080775840645785035250079603729402952944627052405003834604942040285208634511027307467835065879549832572436589415,5527941436435529788316165508989588195249275799030518761150319923911933147853033528394184321594367689044830152229002521448,4660951431707867741017480133550806818297983493094310314129003119985623566795123337054398645061591291956145001,44045416305798143902851173522475425623305254470141391486634020236138302113713721655453028411627868428156478268058897926433642,4660951431707867741017480133550806818297983493094310314129003119985623566795123317247358016585583284164078443,38182514128550852534415197254048209455497191243811704850765364504798591977570414055181606449346333264115524545388,38182514128550852534415197254048209455497080775428590093688078552963785065079251981550071470513606209210306112365,204451227295577830261674961116114085348669358807345343695825981042094442172994161768894396107437114463265542239131375303642950510,20991059131031532993053694296515336091995894957303822698831544089818154454171074146668064068063255665718351487685596276697967,76360514105272211387500395981109863729315797491737227116024932751176862836147169301292888959454561471329112009584,312791155741088583961929295905162931859432085712311010044680548834690893899248852543124877674842365375205970314111857,11539956796951374457588558358465932195529097861627667685611749087136361028298612168650883284249211011325908172570172728925338443102399346,38182514128550852534415197254048209455497080775428590093344793558922228259185650458358507533677038981647809227635,38182514128550852534415197254048209455497080775428590093467399195079097069475650009491857215740168141037721725812,75759250501384472933803515299701787515692096101681783212167329668661614581384080723972074839215614703410660617078,656327848222824095232057176865271115650314904304465524653107106808026725484759586603330140199015284254144894173555575,4660951431707867741017480133550806818297983493094310314129003119985623566795123406388712842147820055589661560,312791155741088583961929295905162931859432085712311010047492739505879327253129232232533647125748406772983276933065593,312791155741088583961929295905162931859432990669305486137470111228589491620175790607442343224855735858629283680463738,38182514128550852534415197254048209455497080775428590093344793558922228259185650782817637651775970342405031439227,312791155741088583961929295905162931859432085712311010044680548834690893899248851213572284104478183473417937060211580,38182514128550852534415197254048209455497191243811704850765394437083678176290990064385038364415833655425993124733,4660951431707867741017480133550806818297983493094310314129003119985623566795123317247358016495491500138933119,38182514128550852534415197254048209455497080775428590093688078552963785065079251981480737156907067996782557506432,312791155741088583961929295905162931859432990669305486137469866023310065480256831940372268302101563209667742154206081,5084119701715686570270188549630321614799184441795998529322510331348284081292222750205864208929276417275240946536550607746,20991059131031532993053694296515336091995894957303822698791100875192629680715812502513091957628014121433636213052514376985475,4660951431707867741017480133550806818297983493094310314129003119985623566795123317247358016495506893570157444,38182514128550852534415197254048209455497080775428590093688078552963785065079251981550059380664862046582674140037,38182514128550852534415197254048209455497080775428590093688078552963785065079251981480734738464880751188323183495,312791155741088583961929295905162931859432990669305486137469866023310065480256831940128879386857743110537179610327944,312791155741088583961929295905162931859432085712311010047492862111515484121939522232084879517889824269649213212699529,5124467356060794516987663682187239944669189419097903364039228620079338899173884528045628795563518117575467465591956286346,2867112422477323975122359362267625602986541566807589940673667094603167153623658158008824687808423458554394369900155217695687238069132,636626845124626855625917656815199308747776844362379342145390935770358783100586808414257820654048651927754774432295821,171958756401410318279095863677053633265630371490232915550153238850419186126001600988064785004411248124841830294194953598988823438,285799435537612702230394084892914166671,23487484783074155775568954478793184030890339207573265617070359796030563045263233276383423428447460117683940383509865639527013803104512913,60277657795739363828296657463389070765867597265536711231785698904329034099466269088487259328977568764079965842422,149240252119376593286920358203460452889410344143296273260198927535928082759437932150622385117283625204515697242412129772366671627703283723263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1954049056350410393402389146837756469458058611723361520326962258738089565112205362191915909217280196020543165618292767380766297008766485595432623360429923642651429271364344257144306615796378167238258524974312187309918968002597681004640794200757365583663075119337472101544810121953792863214278705299950713609233640677049431765556048767499077062300636692939495623919655356125600109983297492486638577193282859796071417095923039061968686914766272792368690941219672157244957051252151756151170891024281576574325690707830149783852825457222436533552128070102979501892199650346039614525624154471357630786631875911907048240603383952203187986254607150131613432243555228883516255693357960506313107488886892027835016776402787050272817671836647655985081174034033211946728868840615962333107875914918002230509823056266032974506702866752309369472910722369465910863925657576178729676017276834368544388258943883159810511990980278422795462578807461293241250562015555191598563652891230226894411251166354471310652687335830646898378242696078999806880484861017058376954062373358907208683404437141915323249860948050406597132474494597024160725501280378862151560936465882508089979609621416011736464525979166469141316571460122537434727683074687646294246860784829039213012814913553314305397552914476229565871238727994020151346684421446129015802177501760248198134542305044364852462891869959915061490195613709815915705882866954536149840322856589969232956840404526991172536320699317658194103973714170762055493282431312705044311223372793050081840290292293778744983939149288886124920469343276852598604226454589024058863091034956520778326002129804746057509672066782203259417475387453905807076554173256581989690686694544439685369571964170986474721938113849464576063688392235788218363886342354353015808858133162918219179438329024187083041917326794137781786069726179480411566417733861490679447467071585377060612195068347043315723576365787366205872080221191356901482025168326345525555923576626706128068436455286428376535966101411505570161237150742151884859878502838764934194061310183737876635439548331761415143774043941243344369017759563378433202108295434941302923398367588364795429285228801039242038408789165330432507642589011116111999965616068690365741014419948348448539304641478569182062829397082293790070539517372514794649261051952510351593965972312894127815618392568323992193016161297581158682795127860435636931976417807222873996435325308853024978830129380588815706059872929419430801190165442738097984870693649706678649097989282996029011434898303258601001208248790347426421714201121108642750056281420984169505661746648121085149852772850827718246967524098259628597666092881609466658248155609281016081185583756425060529303239050548077814041570077784065601243324908754391090004189939602211236819704828791584385048951698040299186493482847501295879968394268340252632806131259625656102788443976466556119459370213728218187797930589956771803655732615882816235802367760837363347696867094013532184995152047210706188166678156648173524938200863788575608816996613718313508003195447762095636983207252558273649930449621721262638367247583650965242692229437511455389859064205986412833913796436133904258748769173006255706413708831322124172487116532909509718535295648666600791416654134374438200807066419218561528492129329178165315817922882632012385174076845580606906936579651209519355978906429481619860804859110497788398433822572636)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [454392566466302389269127096352035094899293001119145483166674291922213012344429070933037561482224130251924040648338541,1219686991570862150468904776200124986567910,109644420801013191209306837692811489027713496250137205556067864557048957147541122310318289514905316836,312791155741088583961929295905162931859432085712311010045684934206087963193144524878649839197910928404977632308997607,4660951431708335000429169179265137605647536365151985927072364258078557524235891294046844881789347111263907304,9266303372397704808731573518468980788207477926439998104460634002973073338411061091964904351274846006022352362,22149352037469993207145076353445358,27099270184569069217575887136402927,5009569941120132083181887508207622967422634701906647838294912822057351055124805930245092028295907362472046065,184820509246382607867198881885473725062202181887718683104305793367093744557435651118813132034863689507185969110228305010149666291,330042799737249488999394805,2911487999336101985165202092232123362333321131326434391976239720576469799076288278224441929529063632402606763846834099097260401995263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 337370204733172786135618513167863124358225001240214538885228969677519716445544422920385854349194504456735687282558459954946946564709953995440466550293698685396797376835703131713027913555951222751010581086495375296995049748322387423814723493036386961488244600888008916870269344837432365233859459253641267156234412302860558022814280423803497262005619939984406295243949727921334597576930665258065968021752363698596794430484733794350703016804531183382531867794132807427375298183173682608388021004723779342030062532564460307318443612759270715218156457173498818335828582450365759939023748072428041390746998501767712855476758412520356924750160419927815364821514446071369092187426195499471131825808461720935669411038090466066349753294471797771288137433423656149588469785717256878890503381815160535048624859190791062795787761610818520634483576935275244161786426024455260334445941436564799038732370764807571345713557964067910699714618239193797252966354783054658824577531061545686643898574931013417513902811303855453035451874329986842710536449803853407129085526841289544226254633719241983672512113795627709998350435943994359970463878532175198936624502353900417155407084752887565013552716043894503485407746021280582995859167403262469536573907647664145192847483004248756961667700301884677161508234021493841114933470763268369769630663095286599956336938990152865380612477250294872373392572760466655609175125818898839271645363597709679069493861268447804857274029579063470129273813309788586687999074358240381402575397188508015667079764037848421696245525515301421669184410676281546710728416705119771335409983413237594485202350521204590628683631981316188400276530704565571679283009370446074125921774021580391908042106912756447416874891815957540901138457183012966831947638308172737390480408467685782879851777237158898192064209657869240928744950740625835180215962221213095813702720603097569491631969738065880607741276122113069094303275698295436723500031437202243659804236064092069774933970170590232408602108926726755618136961191191728866904206401617527241890846315477785912861926630360047261897511915700433381264501164153265920704972757947730856576037575774388113635261375948809981704084106172513581160228800037092231050960072475842990763312663744111102923741037088271668528458532320012215542440570518916930148402762277277897419482091662163319691262385637065395625463045077768291114381258271815996790177816096007363618758950285802662688030045272690447433246776103411696885893435341749566795899704384583164892840319144379351565010596302255979890660682315086752943087693469965889591994219833021793498613374950789466040977711131701668987640129385052051032606113844166562790679978053235736255501366050325507877782217661636296260460850733546443861254729888391814471114613570450567109939040722252998820631084719455799194927292926486986358361015586320)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5084117238639342385668598431418267415041600010424165317086208360996013227938463690245747516498187709136064330053290405453,82973973315665688609879999692552963640733760624198276378274247806547958996773122981979605059818898087823462739712,233962301555014425119827921705714102077,611519768203141123435289358191809673780679496758918508320079655545861349401194078868755976697091627003751,611519768203141123435289150692385760510057297719713372751348782486048828573303320160765434516763312238522,23852190741137406925362073675783261613275655489766324551105803311526620370948862918389779785676102925131656215171364002355216120128057343]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9586659120727581607213332709048051364960461159142043134030832401026860824342977218821738607747414993748112692420466145144516634318062678913997419657899085659099225443460983911658657662496433767781515760948294517454291776338408169243567368537882724805013939852331018839392638872017227547143354623001566521855460091360638872161347578494019581767094446531974565890555000170003908062975038690937628257865630337928505118101375757601478327320725880800045270640758840381751468082583377347548402479362650318052566968777561707749607655119070373875244961573460605693908341291412956102250786815791280010328571918269513368237548977383136060847411631206105666258729392309578706532628056678368383563351135579122411813364678408786902977672276846812415931597055563788767846230082208031029876921064146945119617026620726876810191396107429712648296361579555962463663668432128220047424437927242282819423734606747583482247110833935178700747351828392306158965430047556988176295000900794493051546787387157610199794659677393632697930494125547923643677136897693898145456467483243574082120395490006119772382726120059519655339058810546312885072890342515703083895431617656679936208827018817397790020378417698720385073291061658120278959017854525323566490118796973748763189523172112334922420751691048629116794821781676998670702560322663548196155448148500126992460210882249395904919188280408769973292470306137687824830966607252461972981420280262979503976206091040296105500872484290887877823735703801876237225002383297157332614378399390009998007737435710862054702493601516008559151569846721350806597494427171249667847975490380276699612100961141655730588113371509115581425760186366702944374864821339669742186292732453137099747833009719624345359967825689652235436368189658282327870802307906545813728628643245042275855371210055558941293367675718562466260128514147579422782020144862878896764385510544631684917229034768405269127812145484602847553720600291794935161408067720765822856271871741208392749767933623075894866169559239984423914606366152883703779571122904713233477404436363105195449607354142553515904859541704260305044035911990129330005710302710926106124249631975984318208558751936491762806036172190312479220380789431504811819546372558222089363465090040518207455060738314832138884283005074007752438419951161824888307671283683809928907856420197466725445514804301520073339345273748161986242311578632349319067042523827864239936279504085734458435377815905831999668735803386646684119937477320452441852128708568513895950367000505008217524709560131379847472567553027191499493227856975100014870399531464041515606690971869669047808418318459155437255997660893234892441485127495221143561513568613010230560880988744635883444065320306469815125172084037120406608407840499162827468202556215073918877954148173893708124391420035987135148072973712379349697)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951431707867741017480133550806818297983493094310314129003119985623566795123317249776458682752487804481566,349989309384438961806928633089309765989574527738640667302401123127101140123002375630455287837638414925430395600690039047019671604,620619780107341598445929471971546780882248135927537481967080675238326460027643443450593942650667442573815792667832375,136961765566488279910153840416404008933137838859842888986868373811948752643817073974615121466954509571851901207633635616418977340725143908410,114631099423316975586523764388208163616217658171286624710315119609575848624737787105585981274712124198093538267573517470553496792644295176259,2562385147830997679816124792055094738581706529110786542208705867739135274567707499210773117951844350806574635868890443844,312791155741088583963097479009535665656373128838831985617086279713511173967143624736756719770882034591631370950389829,38182514128550852534557796237897253664463334455950448883098094179721845364899949171022293926068688006882554654790,2562385147830997679816124792055094738581706529110786542208705867739135274567707499210773117951838304849238931821891268679,2562385147830997679816124792055094738581706529110786542208705867739135274567707499210773117951844350806574640268010696776,312791155741088583961929295905162931955774722791844060328211165495499911446253356837171448236566393172622402776051785,312791155741088583961929295905162931955774722791844060328211165495499911446253356837171448236565655140716673669115978,312791155741088583962029473262893846978086125451840473836923049834751156427818779465967490803381108932503594982289483,2562385147830997679825694548046116173057008675971281823774029283228720963415897703990826695338869065791092317210833694796,3712296990905672186214345739050234732280907851914911112137515793613289306978009166912357933253753635702756491177589059663,38182514128550852534415197254048209467257656590801276895533589538024891533966474223267718424655133333570464100432,1674864454005373585503641281463206587176299393815157254092078946817205594538351175479019158506149276106994804038741728787906504536145,1674864454005373585503641281463206587176299393815157254092078946817205595743603799414576088154392948400399846434648822226932721627218,24957425206979715608114619276869395184163740185129005522907956642168917224586354734046667299741400154890237302667238537539667,3046560694211391065443679110945971091816862815567505556995600176045968498485389792143648889634947095401264622281961877588,2562385147830997679825694514671318736792788638549067732287809603065512359221332412655172788847640474959497629444079726677,312791155741088583961929295905162931955774722791844060328211165495499545937017758897876970083700232741419196765810774,38182514128550852534415197254048209467257656590801276895533589538024846916139863146713497323932532775321029685335,38182514128550852534529279226987526381361227160393129664388036417325474790881195117192040486384038083049245749336,4660951431707867741031406155638125778974759166624350631793927806832895140209166396996757260056947430592196697,312791155741088583961929295905162931955774722791844060328211165495499545937017758897876970083700232867533179666411610,20991059131031532993132089737593783689683015073556741252550480461503699248466292787433723398828017713233522989732892323721307,312791155741088583963097479009535665656373129059741788607718622191012695590182478476539481169179485501794353332465756,38182514128550852534415197254048209467257656590801276895533631442931346129617146459607896695963378670842104885341,4660951431707867741031407187680974773893328092588488631788346960611528386658287062022099933849848945859211358,65538393181152750258769088032318348789749420337470899268326169601721902887666370522601747755380269172717783199841,38182514128550852534415197254048209455497191243811704850765364504798591977570414055161799408717677087933113414079,38182514128554680323515743968800269210387360397010931219901805215237822618017959150558924556442706256829958173120,312791155741088583961929295905162931955774722791844060328211165495499911446253356837009149334774852394738621094146499,1674864454005373585503641281463206587176299393815157254092078946817205594538351175479019158506149276106994804038741728787907309842884,37971137020589300609477045115302341,15700944332681375481074267654834738302412665288,315254232085284388378922991936351578978735118167045995762690813505832242906427936382990701340195967790516401783026121,38483182627598191940786495552306732109419961990686207315073307352053802321794721009526023646495210699740837687754,4660951431708335000429169665021288986614062933102765149438763231911578635493983560182250741033495696129503691,38182514128554680490401978731953759355755196852725100264714675355686656458412822921511509283451003042467506401740,4660951431708335000429169664873063351704068357180547869995254291756749191103579639312019386038369138210091469,38182514128554680490401978732378592194136484886968111711600630664070938596712162224851668318229987745371097510350,2562385147831089426493943679925448896162630966767119208799887754636055773047079790358513992894683299613576384772413960677,2562385147831254558394294965074284875267092717026856561479107870876964874328170617163322187783543952574518189561236009462,76360477402574573772883834019144157492068661046223473696771232953008866149240347289523229805415701032191974814199,312791155741088583962830549893248122406171723335223665822437375279532925482365516932630800894779183110380699380724223]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 114315219015013541831280240592321525487820176981574859428684253160497809474223161192403508356916386537437627016038920831403736730326671880211090309846006604184752224024150357937452829906258946120554788283730208841172343520012811345803324234165557016895700327457756645225195048123748378762460981321777283844720468035778990730676099416288443322117434507003283660842454421912557596764857763527408884784625629915340975044707356744932938788548353393530459901252264117241411455017925361232404187623784536547786320262920555163244471995191984627133014240325939444471838990718574712143302000760269550596492244053268243609939943664497104004267260295024346188314512199898243305458538150163996967724583671331776431672460106859745189269760281993610600888063511047312238071760691753742610737749276759558274060338574139418138833970369610499081926521650236556729660955309383815835120408431170111365016730415373818306004526629372891310710641452714393047170903169072831384657690731458524575444861608723613291063083444039088900842728831996863300474066385277698465779815059689441357134843478651232604423126315035313080828821805211176407376293032311267183885038064233874632034104158425481054350148502233963892492492967438152450780272781323585975154605545999430916679324952244079096925905175533270019825313321408032202557977956102283244244303905090807769079605907235900701142157000519438269961345413074155591945596636776310195768363036888696500842966018085915880260203674591074884465551975643725213762938775751120539041295027747468678876134486851943904190583845700326855717320854380781366916324292162607588557783886812003317761370806830791384992281099678907897679812025657285441574388938034283529655681006741243455311047051279168578687679281520599311122309661378249573610521420270725598737666138840591623706678855942219791574521590270308465972883704861750243459207950494061754335808182714812668056751021948631470104336385513108949048058139086048509422738179053930522948921339497647259654022433190573352828987958527377808830073706564124741979298728322452254411113332557097298675005536337745239959843874072139483573573754283746025412514814442128988322292599604182456931497115167041416386085637161335681115046900247154861432838478327502126717408012807321751872287250471920220043312953661831513925651797791283498194752725803286174782612156687770484573217572714469609197090899719984116004960321531499377369252086156433160031190121755180320927292470082737353400940010275777862206350633339264639676441690183968377250456861901015600879355205049171656681933373960484696208580025603798132866337296254772815327429844500061189065608810702267199559590880723426418168668684389862640351340237155109963070040754102040279171019201024017162370243212353503851483326708193004546483115382107149728096501563529463639488883542742995732364114360382678744118824557368930576214852478835541508502550634783032312434952947274782623724498640842779425478461362010705300347831404008783164289295388884027156482156866298146366897117281226671496473734480830004559716655467850970621283009)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [568963797815901823855887154510113218486024915605368172005996601272768110164751304343458494150494038111046,568963797815901823855887147099419507297788408496825131449970498663489091563755205818173117644053741155143,568963797815901823857101300323912479360794277925085117266151695075474623178546491798041714811674422260590,568963797815901823854672867865088723125501646243660623063414588239160388253955311894909754232038553138031,568963797815901823855097923028804696256385544966328281599377426894077363569469391741534424278827003917203,5084119701715686570274016238398691884634786061004824609549407131309312227876086606241613905016751457181712686640776983444,434691563368105149662987576301963287996753131483912759832700145205123643183362571031386892342623880795981688703398814,568963797815901823855887132266271398691446576365975336155200904672442295249977932069919568810557812355999,8190036346062764701237737550403815114707774720258171057057,148890899370232367044355818962690257828,312791155741088583961929295905162931955774722791844060328211165495499911446253356837252577874980999854318192586503078,568963797815958862357076167595390516674322012117182581512401834904835019665164487160797282136357427327937,3107082175729052985513739916788576300206785507859649621100392696946487698963107504318519561974795897812198572552488072135,4398207114772507318418181807370455898930467385676437127690149255707976259264630827167787670248350338503118657228676117448,312791155741088583961929295905162931859432085712311010044680548834690893899248841243145272095304495191094047042286537,8000292136371185334322397955681544338221382414311374429868859322232928870118923396686962340590613988835963850,25453217183572402057328557398332017051293986880386249696054416973385627229905776675377314910640346917636257621394776291128268,24296369238189467009162703694996390808431664566583490060505129249390466615737264204218759069961051546799873433056230129120205,171958756401410318279114240784030300691400288164042689109280125974325829005923098431546867492643229575555013961064842232330302414,1674864454005373585503641281463206587176299387349712324920338291834569900259702800827613128144603296118560748140440573763908794430415,4610032300084324000586912556948344497097586728964575490055414855253704118898951845396033222116218553191789813181777556434,312791155741088583961929295905162931859432990669305486137469866023310065480256831940128849671459621207392973502919636,568963797815958865341198089219896488536944881001331109552685087175801170150651798957332998803232340947925,392826931784436015499941096195560698328844147933227850061202894667133461137871990639497234619471377870568043244008406,69453588600573953107585953849541100524247579687023068278220545630094165025746678634915008181696574423,4599945386498047025108113586679928385907485638547444470173184800713566850778456737775426869318655692492605082651733373912,568963797815901823857344430374949829253965275051578311758944202945380903042545809086321603102688931853273,2562385147830942568657272605246176295863791105472497568396182527383277857009489317359067147021319531041436532105680106458,5538028350021806774994508042054201800174095301076014127238594824289006772027866921771391680437112477363198547011523687387,20991059131031983968387795403518840035052802064809356767751942157588432206984306687932946383174841560253978168945368029574108,620620080775840645785502554282211403350748333662590545300963389102346352428018411516232982563952114282963507945255901,568963797815901823857101478192322234108316228576536722999196260342035087986451756130538215963993529496542,568963797815901823856129965877799614825314800916985503340324632025757865211860792762784659710711634703327,568963797815901823856858466712384263226929345186732177402821394220593105738390015246824351776023771198432,568963797815958862357076434392124805680705085938495755712058917611368448412809102305682346854689645114337,561516770812749880994642771811514088290860831402854629964503356571309288946460085097761579612318339439371478154458082,568963797815958862357076315821025426668920972201807106815641275862904150796871525901116322751644893819875,38182514128553313291812771995210697058895436423499633875005262855526545078689195949714793094597655829411405083620,371650791369757827897385090221248271256997201367568655952780201058452824974333850199241278331367572500387327814241029883842114533,4660951431708335020801022794368645496467755687304232751877962686253248753732990345396912716995355349333685222,38674336559377374348289406599311514571840841313004582813434102907196736039295099681358266593450008891331124099657122999022567,620620080775840645784935125687295118868049324146676105948016367872452314835684404590020918642833325046326984077063144,11330145295695090796410666287969016599468815337,568963797815958862357076167595390516674345049984527663306701121033459760392950655669761327625086974407658,620619780107341599813061331960237235828766061621219784223843800951906424901313832204910892296403790014536622083781611,238297292897638559880828708528710428272377394248805733061467829784103905775894540876895234030051567796782563915863537484363314156,621851092800978925921313191974179431340813689164937231142336291031648884243035579237425976500587968937585251142710253,4115773534356751653348084544889786750135347447820789081927317879437680960805652457184950357854209765989839303076632179694,1257883702847659410451693941747,38182514128550852534415197254048209455497080775428590093688078552963785065079251981480734738464970827578917106676,55467842586218553377578991752023016747855998453109757346981205080848859834782649451440758690835831493032235086839,68845141137698307443637496110328845750386911655964283441781863464756727110670336726533578470390907617588625388538,1408686132440484460920579520757742610907322941216822332767784529286730355964060175944478885927394408301372040417877825305649201918974,244591987909753950417893355817891443711]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16204426230674403011832495184522425865769730649569752406658811078100028396893959875856800913235571330559978534367365995895429024427617617252952552683464898037206707591844643815758937276719315979335529037665954622584460162647586930801471220648288139255865684897464167921991910630518681848574501552233109600341117853426671228379052362562180733214597881403283829517624462996484372314542969865350062865207566807585336819707413306964819283002150050676501934345427286675317857471087066622221555516289235412042333641670395643439589927593072979214632214432355274887380785006670457363887871673051445452549497536044084945649288556212542134634460531064976620263476744164662474793789932327022558132103421832909702809805188771018544043081318279436841035516518924040001810109908730955646718927711979622771728967195805792468436290124737686733840933240372913058460002869838769379353975126097098497645348656267474861051399517004976353631835229052917872750025093992944075433320984310715922452472038223385584441729626535132033743802988028564799320069270656045119810024468582726920502477110769434804133027763838813181473067430507508298071646904860057318361932937922924672874003709042198854374374335891400442076204291251506517601369284834074672396226512545362541012962534188231281855429444514720628581292978245882182095537639980233157273321199795966581825591648177148674851979582175240492422779490847938010479725814612016516223836271836915251084614347947656514752986644698953410518910405199869094453363378332252626069415868198180509148284077459286831887190610435393428454721220821787088043800524481635357823946603571280184993832027965210502645190091310498437264689835211753476694279948293435668922597545818855826187676970705738212446917113262274971775344553428201472380782743596816733717484985837891967908761249091621875240389133416029283479366974222277685886989486285196981520264893022074815353003295832827536915799968771363521060311458665197065175682538241410778973791765697415585648411328193649854409188267829918766630734929492154739253192557930113251545717416352843486061757067697776849389322052520094833756416079754867521190853390323839487284949337153693004510744741622627296629333854874737856237059922063133708006539326101010787001722135558256335359657435865309240357905590631168985233619558043282430054185102528735120959236240397120276904648622323939609845792947617616690617079801621037892140131042502369047588425194341907289573461820971481497181849558411324653455322040073496421329187123739147088226670319353795323899116262184087811373382550127764952209050783253679786187420278075689104376206330805747204253746599553295982149188929265746810606140967641265102679341693771715315365808204557494121916845426691371119238585087325864442880161214235181379539462834138715585069642979211713332792134635896491148399293653037470508552620074152031632233533458342545182665886554677542005254887828369095173017601581306156264777981661975928697307848391786301452273403288893897104786303626329742951565296779265904264676577422545557474243511522805524905528179236569738700939163557716959426894871972312505203339132783004847063510)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [312791155741088583963097466780854302019286349740237576848669827465242498352100694624280232793075252545356599006442503,2528923897170846287595464592631431689727245233499849261129414710762870414789097197087116421063720153696785845970907648369129269867593,568963797815901823855219339834568804323341049202849833325341863450142863017333798526107151285381876528225,11389260714246966523738574615261139177514541265612025419332290076486201288806096389804748709466346409156711610958939652546670506784025429208700400747,14117814950912217099752876686816366,568963797815901823855219339834568804323318011335504751531043157151794283122609958523095885904157872338076,171958756401410318279114240784030300691400288164042689109280125974326632622070792371943052737391020309859820276995953031183971490,4660951431707867741027427994720500808324356714103599032513179755247003447921476736289324868014993048156091753,312791155741088583962263100925485154817493227417103945467628122400692398581225059399738959271927020463228294101316971,315254232085284384550766817493768762647364845045576492965202355078044468573910606047134222299714589709470986112447853,4660951431707867741026930610760854991519561523790136773642818696927001333028362455942515831749097790092981614,568963797815901823855401465043214966423716710889269456428540302962679260369664987430556128073390317745520,562748083506387207102894631822968878396807908947642616878379888960355630256059677910792982508966375918529752288310642,2965865385521175172016931603393114112357380928538023689026505035325984694303865259300059891775814990230761231009737454963,115656872318617111779566037853485315445,2562385147830997679829250098716191145474475401468401047109423517295347241647283477343719407074498145206612037707268994423,568963797815958862357076464034899650433651114372667917936163328048484522816793496406823852880450832938366,38182514128550852534578166597660598525324804084146228187835761046819997550929082830835672289346220810117228639618,171958756401416475294420092358918852237958621621071921655426343329740599210099374552115456635716513181963450192410598784725267864,38182514128550852534578172069005445325724807032566490626087812638672265864615081539148472229489264023186786334117,53062934981458148152220163122798252929291153745594819315515154443984819724531563846604845256667954198728233039270,20991059131032885808739580008432044816800188507177748548004854666716390509524429773842604594798757679515637481895481762231723,4660951431707867741026930064288885511438174971341923132943310104895472244514825420013103273417696311232279996,312791155741088583963231043384431965240077578727373971469657452609152436832774985991064631908082803246453662486214086,3550906373525240399360852092547525759168585542718909704113626272695999633075364826934479154943018809206684070038997153233,1073195599497202955196980613213936847475272785376610648936163533177327713015856675686762189961801165415802164931605899920374439765088313127581151,312791155741088583963231043384431965240077577291756806507171270743240584194566024705820537707368593127369647734240741,568963797815958862357076182428538625280663844248032376807171428895881815978941752445979545635719548614120,1408686132440353327342353315242423363712044003247988044173284953043583159046011303410200611445839692286159300741818759066809035503082,20991059131031532993053694296515336091995894957303822698979823796487630104588845877231519716867632733860646503523475330807287,401766503427334368565388813751618498884189357821840316348347363391835160394485173376979510288506266190083136229904987183419600858094850021459515681578414013930266539519]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3566305909457783484484639539980175962912798663485358657879953020273660568465183631712262115748374284804722836953388242536091665975481628560120393284431926674049697575178997737930979281750195313934698176822298462192975036155022351410764260445861951514254664110452429772069397752940307912487462238768592968568601714530534506727589347089527055381496622659121923032879117567402038734574390898379187587989431816203691133663102202136409149446837577209910662789827681546074270757646076418699942523305965200333832672965017982445384631469924807707191062694251163259290879423295031226550515707984429654560741639644992642651390821312459751463543701517445189077300943194819360928726292788176574281873397144646599325364397836175827647454178865036714577528136132680290153628437416196154839503924093007587996786001104125630882994099609818254719643505856735181537221968527396575367234636067421544429834788405248568377834665624747159858605088641636621419701717968678047549823892623589698914243150934300324455034667798452223439360560387795376366671035513635350417218614283893613155769000316061963881488197183356741273950730417590567490787781416335922920008004407305024727230968606428344002555227046937953964980002848816100485656742241604170730508051682586117264162642806665511899202271757298961364814929167552215372539734665954433757283603993018913774527280832078561804205819529190874151282717650209621615111549271186852197670907308720645246987614017598340836443560802050872584814358992299942780461871936282202993692263057839283202458125417757576587730977368903246296640070546010769631696646174570878560729836416154701910098733093334806002598737370485744525733528317642994509477978685182306273907524609026409473667409289389085523623131591577664230057885274788372016770096382467357199771583330508174822936837237203067582480322619309138715115302506184127053441814768444343888441217445746105787834021493364109518103373105961034228941528089484403612105805038422018065168690799630526833607681345713246792709992343904188085728538402014156875917873635842363271096461029160650058523239916027478832137292044136970743613297456559905679391426973991108115511359351785291184412773499574148940130179650962887451305435246398366352655311571761786930507066363696385087797419479875359355729144459390365144166832981454737484734842977968353924952379249511931858326268787849210471195281216245980299939597293393090147938883266500433355488933284441950305727617149465757843659221182119359212269819512612452491412036239889319327525670343068313883489716804493766871594291508977826235453318530307085921223471753999492735319605063386471810296038188139286490172336087391733888068215404707785841598699706910737600987234576132183785407704807235713063959905235983300344883831257209073451200877609561420745134583523704443202421418204840115981242923734122521373512145987131137605771511298987712050377234464673725780975246788864704194224153469001879137717176891090311122749519058038729969)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221264718500135163558540718089385878526614932180226112910750063062672404158739691516624746342]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 359 s19 13824 (Replay.Compact.unpack 359 13824 17760041391937163846777131008189376748056523870709146103972521291222873627012693118771584250680004687565318162927668332312792757345225407643552172070405466592777424761164975333035624425355100178416359604118357251488386851588863351273058533516469490614109116997635298372173842529215754087202123125769257816677682115331607623994322482378029524148737263879551527109356389532893799986249066034094639332669354463411437126413239796274628518697356698023854525229829649622341097628473251991735238016193754715092195265497534382044012441462068904108705790110610066104238386076826514403373805713562901085021121686734274810528704219492223412044863490719242981433490973730587242360921565935355381881943880818776221572191570099311680241832864819431304168343524520235382008788538736952479940835666828330125263376634093268416439873768422285352589417879693342158281755222341266868509335152189669557312165648305108176755498459180636118200956164285033573435188170751159920397570233413480181118725614330921171279953340968714563313309495399343798588699668348483722115601242506508282725443193024381869980300086121295633916561452637602400827436550964849327787761422853425134818046085801232688981318670680186907494036446971969463908422805635183740622308398583853039833097301941558245650814535725911429089185228199037473119190662080606626554065837469591762233445934599205434564477629028041440734267309528202576451561717218201803222293524303171714816238736843861768841178244343140777718552666581310095017695275862467549159914032884344555826466229207687536018489388311200955453340446693693294236403743409100222406666297264585908563411943484516950915444419295245636763814372909961029578924209894458677761486515736296397814168962955671597762293622384113068874105222291305029147110683923567756795441179978577987693477817695429571613186359698879922249441677509998387896906537717683136518906440813170945658774112738081607110132893414465432394609685179965440187000195995673968330053218680808984504)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980216988709734009062693073374952682822825079472136 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14182
  rw [show get s20 14182 = 33471151037801232743981757980216988709734009062693073374952682822825079472136 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980216988709734009062693073374952682822825079472136)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980216988709734009062693073374952682822825079472136 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980216988709734009062693073374952682822825079472136 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b39,b48,b49,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j13.mpr trivial)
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
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b39 b48 b49 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
