import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 4342025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47832447000599))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4210967)) (.fork (leaf 4276503) (.fork (leaf 4342039) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 84114854322197)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35737953378329) (leaf 85214231765019)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 22542605918217) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 25841409253391) (leaf 61027123585063))) (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008655923))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 4374835)))) (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4374841)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260921)) (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 35738222010401))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4391237) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4211015)) (.fork (leaf 4342087) (.fork (leaf 4391239) (leaf 62128917192721)))) (.fork (.fork (leaf 70926084087889) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 53332287348761)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392)) (.fork (leaf 4342105) (leaf 52233044189211))) (.fork (.fork (leaf 52232909905947) (leaf 67626072694811)) (.fork (leaf 53332555817045) (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 53332690018385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801482776643) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 70927023743087) (leaf 62129856946281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 63228563054643) (leaf 64329148440629))) (.fork (.fork (leaf 64328208916533) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 70927023824959)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4538759)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 119310501748873))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4522389))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4456855) (leaf 84122774184073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 1044890913106887354728030945318)))) (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 129204361732267) (leaf 97318390292525)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4506029) (leaf 105015105675311)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (leaf 1069652736576092392370625183792))) (.fork (.fork (leaf 4489649) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4522419) (leaf 134702322573461)) (.fork (leaf 99517816021045) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 135801968418967))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 135801968189495) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262167855166)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4555199) (leaf 141300197744829))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 122609976598727) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 114912858317001)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550)))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4522455)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766861) (.fork (leaf 139103053652125) (leaf 122610245099727)))) (.fork (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806)) (.fork (leaf 4489695) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 4588005))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 4456935) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 131407546245347) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 139104127639725) (leaf 130307900154029))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 131407411798191) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4489711)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 141303956300009))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 118207231483921)) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 98418035154991)))) (.fork (.fork (leaf 138000454344751) (leaf 118209513185331)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003138699351)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 138548129792016) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 138551351017536) (leaf 13422362691)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 138552290541646)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3580043) (.fork (leaf 3596427) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4137099) (leaf 4169739)) (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 30938365968))) (.fork (.fork (leaf 31609454608) (leaf 32548978704)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3137683)))) (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 49 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2482339) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3137699) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 62 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3743779))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4137123) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 19127599168) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22885695552) (leaf 23019913280)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 13 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 27449098304) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3137603) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4137027)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 17517051976) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 23691067464))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 25704333384)) (.fork (leaf 26912292936) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20872527948)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 1 0 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23020011596)) (.fork (leaf 23691100236) (leaf 24764842060))) (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 30133551180) (leaf 30670422092))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25704382542) (.fork (leaf 26912342094) (leaf 29328261198)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 42 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 62 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (leaf 33891663950))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 30938923092)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 4342025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47832447000599))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4210967)) (.fork (leaf 4276503) (.fork (leaf 4342039) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 84114854322197)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35737953378329) (leaf 85214231765019)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 22542605918217) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 25841409253391) (leaf 61027123585063))) (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008655923))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 4374835)))) (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4374841)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260921)) (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 35738222010401))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4391237) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4211015)) (.fork (leaf 4342087) (.fork (leaf 4391239) (leaf 62128917192721)))) (.fork (.fork (leaf 70926084087889) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 53332287348761)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392)) (.fork (leaf 4342105) (leaf 52233044189211))) (.fork (.fork (leaf 52232909905947) (leaf 67626072694811)) (.fork (leaf 53332555817045) (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 53332690018385)))))) (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801482776643) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 70927023743087) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 63228563054643) (leaf 64329148440629))) (.fork (.fork (leaf 64328208916533) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 70927023824959)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4538759)))))) (.fork (.fork (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 119310501748873))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4522389))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4456855) (leaf 84122774184073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 1044890913106887354728030945318)))) (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 129204361732267) (leaf 97318390292525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4506029) (leaf 105015105675311)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (leaf 1069652736576092392370625183792))) (.fork (.fork (leaf 4489649) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4522419) (leaf 134702322573461)) (.fork (leaf 99517816021045) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 135801968418967))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 135801968189495) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262167855166))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4555199) (leaf 141300197744829))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 122609976598727) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 114912858317001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550)))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4522455)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766861) (.fork (leaf 139103053652125) (leaf 122610245099727)))) (.fork (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806)) (.fork (leaf 4489695) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 4588005))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 4456935) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 131407546245347) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 139104127639725) (leaf 130307900154029))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 131407411798191) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4489711)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028021))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 141303956300009))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 118207231483921)) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 98418035154991)))) (.fork (.fork (leaf 138000454344751) (leaf 118209513185331)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003138699351)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 138548129792016) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 138551351017536) (leaf 13422362691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 138552290541646)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3580043) (.fork (leaf 3596427) (leaf 3678219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4137099) (leaf 4169739)) (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232)))))) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 30938365968))) (.fork (.fork (leaf 31609454608) (leaf 32548978704)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3137683)))) (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2482339) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3137699) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3580067)))))) (.fork (.fork (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3743779))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4137123) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790)))))) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 19127599168) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22885695552) (leaf 23019913280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 27449098304) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3137603) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4137027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 17517051976) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 23691067464))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 25704333384)) (.fork (leaf 26912292936) (.fork (leaf 30133518408) (leaf 30938824776)))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20872527948)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23020011596)) (.fork (leaf 23691100236) (leaf 24764842060))) (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 30133551180) (leaf 30670422092))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25704382542) (.fork (leaf 26912342094) (leaf 29328261198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (leaf 33891663950))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 30938923092)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [258740527919806058192113664,43893531317140859200334999466348546,244597423605448176702958263867608043536,2795589178279578608743152335584827031729545696354209435668,43567507215594198805125342282715158,42512821916204311943080085215842327,24502874215652749248897149037776920,19180040270022906191279623248289334568771031066,4536095224758256227553485590555,32886730854116157514563312765433374896712696565791,25151990491887668129870123727786017,1644360053834124851059899494347431228936229,204715716399240931661029344854877540391,43567269502090665129625028923592745,196739373710084838569004015051107209314,233962301555033768375663631139632320612,142012026981,3169205089899514502266808701030,139864739943,334986226631124635566015735788138664040,145237708905,143085244522,3644650234838908657026756776045,3644650234838908665822849798254,147387617391,258740232771900878839222384,42269670743487100654289191162679410,2951377208353343733151826251891,146314006646,139865002103,29856826167367962444069992996016248,3347527697054309484932488564857,3644632100508856551023087980670,16227651028448488187694398508830848,42918648374063510722972253082226818,304677643984648196863725700,233962301564917945434128989302559871109,212692057929625910616795628322530791559,3169281252668872079474821173392,25962752021863400093065534578921625,212692057335377215059369014069516308635,36348613611995264012430942070116510,1644360053834124851057981014944967000494240,196739374185455023761037313553412001954,24016036828635119678110564402598052,265862232723678548598829126245079847078,3169205088866370713557492830485,27748455931736395234254251935600918,43162096766047774152942870219264305,2896553964591018391556215411051490582794546,24989711368122979023220606944547131,751328401830199965595201289394025873053751355124289859,43242750948432238402841872903016862,29858083935000943687662457752916403,3208861485626584720714412200372,2221527468443259419003644089892925992604085,4075425880011643699912194503669118603582262829298270442168914589680847121167607154754740281277312611714181413931413770678,33551152801252947339423164439853293242823048405570390787187009895522580257850947765108457479236673258122751764883895931212215,35864848692018817766041066168093603462128931212861186472447807129846857582222919683834759944779572191374582846059891405197752,4135947361529305619983896615353013814614811694792113917733128716504610546747351399750358575967321582986476284992269947321,3893861435458657939702013154134821933756842345751249652746520791034274558390845387999164889749206444990313240791454159290,4700814522360816914288174931827465099803569198801495567150843941303245004548231260448149679219838801571880733088791237051,37889938074459964754846613085688254,265862476172014914599720371986606068159,297767842154862020708585894520412967361,212690516010896621932307325074059301316,265862395022569459364472591800288678344,265862232723678548598829143839681810890,2911758290802637286683556647371,37484091780545179706195625076265421,11539956796952614038469370983074695964820174106164717263798080023808524575816021967622391924441039360997154212201629711532247187256873423,1408686132440323059219580908646088074312267445755242075715011469602266201384320077467915841875310180590839108493153409868181836763601,25962603507745050016945417319125459,244597424051106590845695162835050861013,34887794776707811614253449079099863,42594189297145527381072347183256025,24015016763624158979734246875468252,212692057483966287548203083734434746846,244591987919657472650655796081387278815,1377018814961397306686435673510585542567921425727230434,5618723658712022661698740413558708771688013012055145046082625283098535274659907279724435809323048512082264187695125336547,44542568424457712653901311507501541,196739374274643526250824648695112405480,200727545010123037155373195676716569065,206045106198739534249954757431967027691,41945152189828673927506035142103532,774434135626315931981626757032701447169906054761413388441035537988304995626240022170780506100832370754463710190345199826746101236797933491425773,2733473160643470340087429075438,180789044280418483373714350468254405106,291121134486348403863161126539186868723,200727545010068633427437175704557556213,5538028350021806768271992939433614650615209706029231811306667178206640036471880992392259392033044204849892213570976977399,24502874186638529578146048844829176,200727545178486508832921899181491556858,2674044785497858175912212894203,904031575804392245143645056591249485087655456158093821,2177945402285968896952347396363626518450686,204715715824799277322554708348766392831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2783119167130206854195327455267820440688747784369360286913626771986656351227575068047822600890115373012416310040579736825475603075102896830673546733882423840940049816723236737693205252674380670930510611070831845704161128932967530589222025155473647804681214993810021931999283772373395177741449979544391456048062579541651440116005661459488241377568077678125546905687643807407620422913713586924754256748245613701585349681552044375421967678856575298352531662460194317788651281488148304659588364840502118663217435311136477929831205115405885418168551747905540614684635186165312738202520020916694614495639101708530031990215809533807561702779492568542267571797851419932699807604281528610995278929451633796419112407947443408241854336344723973057264428419184038616495412800019848321995087564143883902751546491764133136929469089469497110198652649867314609148539683638748410241636960790196145126324572103535115884382903816515431497965369471747191172086133143939798230484520641333220373912428541030551838748816042950909211314892311393869386160672022612791107569113250998404269400900835509132760183059103271990627914634498934005636238461074695257362393475786375456170756916497857658981647269186727814761278898342865768635032658954245574071411746770078774141420281211164812797680137164094960337000905768168977671867113403447327070016382934731070994067176854361957786433149132058939182887933116896659137799780063081079535576916770670958057244784596646285779964559686090114199984220202533497873387271919523720547360155759799708572655668626413707807270638878578185322286779750758371923792617348912873874123740733328579207433383025649441879488773294295672739748336673300179493144670142649152800437477228951755670265325605752848168616017441404154382628842139281845317661498424451715346878046289329533687373411765182744307532100344275986881699195670574587204531641526748271131215923254049580210962417955886317751176602788717441771308267402563467576086432166125182622627831284519740094974167510805010939481583436825704733727715176304475146348895064196001812854304761377223142177876604704959581055351822386981641672755097828245165619124809563202951156102260696810236343589998550374996123097123977165696110733686665406988190225856434614119272906471640967374534409434362146677854171174939875466543950526169259761251393550745396739454537878116451399060108232405889298716356334116033054460400818110858333339258882957699357120765790966240865799021412985161648554135982940023274589888439014837244940766286824191466428669952732370457885703218125266698677760881761747694751339719446853829695943113285951386865990548980829269819004955103290013861101630304094883623504977682894482121732032085333224573236668670518107142454937332803708476471827536789809896586360064007396763480202646559853173723600522736380756179333396129495550814261805903786438802116865518150567246749069343562098186505302634732417985494183331744009462755424577433469055116356589570430232390272903811684322721045289887052296117290188997816205578536969532792317153109200460697583008116991503694448579914543300361822755502570097399885744768682069897641710959178710574100039886114083293300947443408618464040329944961274520244256083798058050058284439846346594302338745333125109921665777754160971713646833260910280398266992366015349672599918415297801638945672882576166734)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4267077238150906446800720221963382243718557636121098363585327026159290035010466966910480819715476365940033621115640320514,110356576607101797108096338200095887757124739273221,25962752096817538833002882751959565,42837340469862738669863241236419090,43486615319706200879726026239840790,5527941436435529781595290544010887403120668723739117217618406025889803405490804856230401774219895882744892838633829143067,5568289090780637728308664281073434463657070376752073835006385078335751024584817999896489982864898036361078825695903322652,44461418928219770589912170619212319,45110475893359959425771834543510049,45434994447018386152554990564086306,138791064099,138791326244,138792374821,138790015526,138790277671,138790801960,138791850537,138792243754,138793685547,41944676733798531495709248820711980,41944914447302065171209562179834413,5120248157181329974775091892782,42269195287456958222492404841288239,145238495792,145237447217,145239020082,145237971508,145238626869,145238757942,145238889015,5457333041331590874845245465308520529542406400003318576530709073314744798283854705060082974743039897617520239446828618296,5457333041331590874846886504151430047181965830966443137189442684109395072076281854814747409091142113916567361275199328825,5497680695676698821558619202371067590078808053016275193918688125760692417377867848726171183388042051233706226508902797884,140937761341,140938351166,142011306559,142012092992,142014452289,42918707850803954107855503203832387,143087669828,143085048389,143084786248,143084982857,143085179466,143086817867,143087276620,143087407693,43242988661935772078342186262139470,144158790224,144159576659,144160100948,144160363093,147384472150,147385389655,147386503768,147386045017,147386372700,148457951837,148459786846,148459917920,5578376004366914714985366676496161711151611359042188428694646230652587655565894136058347600678046358466078200633051157089,44867086978116139380684467528077922,150607008357,150605697638,150605435495,5659071313057130608412114150621255832224414665068101663470604335544482893753920423390524017968050665698450174757199516266,5659071313057130608413755189464165349863974096031226224129337946339133167546347573145188452316152881997497296585570226795,43243404621879115461828206064210540,43567923175537542188611362084786797,132933509403897990269499990891456270958,127616597381139409817474135336864092783,43243424431337890851080237217976944,127618544730145851462618919374583894641,8762595218031459531729811590746738,42269611266746657269405941041074803,44217594224227918884573400583508596,44542112777886345611356556604084853,45515668438861625791706024665813622,43893095480028267547037878207058551,44542132587345121000604190248211064,45191169694661974454170502289363577,45515688248320401180953658309939834,44461220852975272587126889360790139,44867027501375695995801217406472828,45435014256477161523720047385776765,44218069680258061298283212308615806,162184964378319169524951593471523164799,44136959851301934857934275641283200,25963197756440607443559670334100097,4095599707184197673269429252911778960305547901070604344139039293887033722882195772107966000883382966079437471298229473923,35864848692018817766047788684063985080401504536482183271148653639417310370813464837450986310716566801207837321111868945830532,26286993318058866233089087030530693,37159692081219635016118158491751046,2931508511770125558515583160968,2931520601028285667213412930185,29857420399139886651724736125899402,3169281252668908119266956415627,3169281252668872081673844429452,2614616409171798506208734876301,2733434475017242671953838477966,4437086614293784211702045217423,4437010451524426632295009489552,4437086614293820249297304687249,4417277155666058993048671425170,5070913132336882679712627823251,3644650234838872628229737812628,2674044787859293618926168248982,29856974740725743914825768683082391,216680227991626147812073673799340495512,2931567749578026538715247284889,2931509719957967308410813944474,2753243933792595895187973280411,216680227991626146631373964474400739996,3446574989898129970780940669597,3347527697054273456135469601438,280485769175771770241808299742280749727,4892646137836059539611008307873,4734189810446059357424277459618,3406956072347351475513652417187,3090043418600422826864724939428,4437086614293820240499064181413,3169281252668908119269104423591,3644650234838908665829293298344,3644650234838908665829292249769,2931567749578026538715785073323,2931567748397308810611199840941,4496476307207549781085215986350,29856826167367962444069992995918512,24014927634359034497631122274652849,28559851265248772635984480359682738,25962603507745050016945417319617203,3644649025913053013600563106484,36348613611995264012428742509990581,36348613544294680262278551577203382,24015403004544226530929624579445431,24015492193046716318264766279848632,25962752096817538851015082238055098,1408686132440323051830802906443461133144304215902397351243910587833422047606373929003493401018700438958844979623052998192692222595771,4549711394572603867728902718383357571207631549,35374939035030261663501614721929919,3211666669366701461346791100682493295813825217,354244615838900883189965544579389297347,65041908008317137881781279712488697998694735745733,4105686620770474659947225273713194001572951024069271894033410816375499558634414392246127985135467751475289672867343602375,265862394982955378107340423002442961608,28559851377683448706738262461387466,225985959678013489161866788594483073739,34238985495089327314007140776121036,108163253709872121097190598311940256327146248868560,45284896247279859970828620136770886529174274968465619544227993662056907924038613710546939680315367217926976997147219163452114,265862395022569459364706811967606887125,29856974723800339718400574065513175,305740289611161949215212099532488086237,3479275619725248328983523385117586881175982815,244591987919657472651178308204752179936,212690516020836410021178806148493480673,212690516020761455292052988652118086370,5527941436736179984163456030813619215523365087515702497983649969777724733095404654260693314993601641299347961305846878947,45367528243378641045684168074385470964923209746879621706385254918872036445036295528083627844516581384291876915954583534146278,5527941436736179984168651151888473974783783505857635931314672899557870410974938909554297723399326570574800443128204595944,46359112196564013944112041036434627524665816771326043535312228111783645131890762546821411660176154311563263733992118571602669,37271235744338771046743984843775147452270414762735,2880193821469335973430541766318724724396785,40891804032532165086670311747457778,233962301564954213651349218352329396979,25962752021863695313050305719440116,372204367015233805325378681560091398902,212686865177187307444816908431369081592,28559851265248772599960081387229946,24015403015424558907461287151801083,3644777174263631538332431291132,36997412994932236559161740448994045,24015403003335005581424214561460991,36997412994932088985341109347816195,334986226631124635566015755579347964676,337644682622694467902191211262225814278,37159860451945310204367207345001225,1341090720299871455868478214488672755377476238050759435,1408686132440383588089275676149320744920106922482850798617041215072177059583745656909913457352701529702213327876301768886988079993613,334985658634516796935778865867843703566,212690516010896621932289288684243522319,372204042546194121397460360335843201810,25962752021863400093087530986476307,233962301564917945138891016524679582485,32453905642403350847595833979310870,372203474559489802933572223882201469721,24014927625896553688260121381278490,40891843652660117640549271938536220,265862476172013705378482625205320028957,1644360048722908113337516836491368429032222,29856974723799896564089489206973216,1481023850745019875295676635358312045744929,253903155390880393044860577660962050850,180786690887019922300633359198328099620,253903155390880392306648525745857991462,303082807254493345407687254275701084967,37484250253795169763518807280128811,171958756401406623439890240918227997022481333148105315143442621916105976692839617174589479610197887435520800171933477149740208941,353595011675925481313622101479824364334,116933333724601831631168808249352161979095040955186,40891873363221060705815666282468147,34887794776707664004217072038155060,305741587804222453913786439643521487669,2931567749430452586125570872119,285803329839493228493781202322612228921,2482843722555726864727908406820889285628731,774433391252568589952131785468706073344494972885190426682496989512783069814532469001607312681315712083711006503201425109363634831369075400217404,1556445692958167034028609929069791701475878383528116597306361833407034736403669664117855195972,882052314252975424582828020148779294509646996584400318874365530951,36348613616830967308897256181633865,36348613616830967416983647238525771,25962752021863252519134941309997901,2931567749430542671314674815822,2931567750906282192812317610831,13471261792859106092296916727057369904702591824,24015403015424558925480083706876754,36348613611995263976402144514282324,1742442458415276322546730454003616658527065,293804840485018155139463484899852165778649125284375194662952922902922528080758651347652535337745154320329727812135887699557061468,200727545178486508242608070025156170591,334985658634503496390561780943600489312,204715715527663444600999124053932512097,36348613544293647046401456796636005,265862476172014912385984982352971141991,2814859607507293618933214021940750292456297,446096283949101959950209900,1030085803425866628615685378927,11683460271360928952060639893885810,37484091780545179634014868556157811,52093929536524157817720,244591987919657471765212080543328801657,5457514044748512489851458724326580246564777468854414316882263485484575323986814571569215304932728177397397843401074905978,5538028350021806768271992939433614650615209706030004860825628578438718348673261039194982016037129812553383277808006042492,5457333041331590874845245465308520529542406400004091626049670473546823110485234751862805598747125505321011303683857683326,19148843016445345784024781799428993,86177518466,334986226591504507170451836862151267203,236968727547448260767086522290024252662352056466834517009813836680,28559851264039846780347651235779466,7405832655303098032851550218666524904986062293192180732812,5578376004366914714985366676496161711151611359042961478213607630884665967767274182861070224682131966169569264870080222094,289791500574969112473386983034631885713,34239015205649089571513020943799187,289791500535351403996074101564446774165,9024387452232821558911250618473614195940164889310489744282,79197344671,7258713083013303670230472422430194903333420135508447859618,128983942544662694295178733459481759675131256476583,180791640716103037802978328794078909353,3971604240612295381216374363051,34238985495088146722386423364817836,615378959296248039395660719,2765985240045132897769147393483157471630256,285803329829580036330057194135986017202,334986226631124635565997741180838482870,5659071313057130608412114384330398867757057711343511079382708425790532117572608769803641218911851144635178280533639664568,36348583901434321181318742463747002,25962752096817538851017280993006524,200727545634048443732645679314963469246,353584951521513355536728045205090014144,305741587685376582922209231596652204993,36348613544293647100473241506714562,25962752096817538850997489246409668,24015403000916416018380011912565701,3169205089899388377286107468743,25962752021863695313034909334672328,271180037132850442251912447342781666249,24016086405474498940258565040116683,24015403015424706445376282910921676,171958756401406622537719600691626353278635927842741594293952805146230344636085866832955562427799586012929314671982070719290905550,1673766365524791302366815818372878419614607547824430612487665126519647755956504434993227726769673691481919940292088949687847950817799141664592853,291121134486348403863161152928271242199,29856964832369726425382651124257753,305742967166545125882749791263095395291,244591987919657472651088141645614846940,16415090826825700055800632573809323406120719325,94535416946571769040725922489343438375232672700314876862619367170981076571638153828721743518449073632256303576084071043428301837515863725022,25962752021862366931282223063634912,212690516020836410021160769758677701601,1377018814961397298710094143134070100016189727008232418,196739779833647096794409754901029819364,4152127990820226573958276153550868164364326363594021326639509989856230,353584951561122601090581810463697343464,29856974740725743986942751649829865,25963197680277837977869680838185963,305741506674584039602324779197553578989,573829897749123158482543377822569369742654077574063928360288933910745980283448336494446297225449859498106494950413294,350936555684355638941192705867319153648,25962742176372263093350481607529457,22554663466326436531393935880426482,29856964820279139559226904380085235,40891843652658051298895665718629366,29856974740725743986942745207378935,36348613611995264102518327780742136,24015403004542750683297541253534714,24014927634358739277657348667315195,24014927634359919941346655232824316,180789044280397931634582743388680098814,200727545178429687696068507728335016959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5338015670151484723765412033180473479328639547511196037958448617725336445629571856820094671577957423384088170300702591730408193633835060196484599376428320554923666045127873878446628083348887766104789574345396258149475618465766042673296174986088619256129934789620635193605103176793080696119760909296287739967730436228511799336457951052720214166869733054166579654842545878374459297559709871885178901998876382043251500043146240500167105390269985806020519600490276837237307090365615121154558237115806442845507037209951246418424531290144645820658793623332116114859099886027423906537634521616927355762626469745709180962474440309627735357187349651140836993262547773526074599615078434353431558799457183793429008145856153800393688692667691270148043902155373437535923656959122744352814287034687159779931053058126545886161080338740232876466977295437123314631337003770975243569458000630997862273692593291280016068702695183166165583801423442175036169995177662840334659890340400851473505491410594160413248398338857385379259112740738045347517298476503056989182847722028387770765788748324412315360516779866974293191819067019685935832332020958946429440950002541574163600220551403759449562181382614805988872690515027692013157805090722753043459512057882145993858829014581548770861666036141528450453140415326770600137890499016853147915953679748000486587030472797609310967393787853725882078963363789113811728429898120022297394707453024346762430080223798765242327471705709602203150715662158492948983858456058630236663252413319834374051785055758155725618830159526116286122306068372031742877521386264023967470772636746012437143025122345053610179027174563349846388468037560469914250869168176125944840495318193362010131867461354871958212456536294935475672857988155050329285626213903863555268360579905706970909127696352863313975085419850301400692749952418910544537485466049990071722253424011859237577822766795488396959964635977180683975426402394934199426390455437332908352276158509247243896957802671714849035259662275750767068322479210368837184385583487450325690120410172087950656812487915770627820837148150774632192059839850618336627553276213752888421986287414442440059943900890880972771065103026603146969933644669128688638312945609074395824042581956746338215649856342932067264778755767984888291180917377309722975288281304161642910592914798247785763040399517305033207475345737772585942235729235505142951335750998486290178844684477818891865966394414595065720527077910262993957773825726103547868543307225623936695146566165575015122002392049741506335218290793386429856942313486174694529112017949279373886415502166442615828054908738143635221188415422193686636759050936767531114053445877035632825711993847785837986536386022075946011292711668470985310932078567699792355431831698640676874599240754374727453248691143960618367209987008444411042431902247439527745969095999888000849260488631154202513702222886381766205036542660519865608150974349537818906205946979005827051977610528870438122079247350344216333198459101757824926359695457261735760632500915191072543510997727703639098625259349708697228239175301321185720882121149564126222129580938343817229549159882793508315175997115396166953516105476552183654736944512664106508226223330210306753824728410548797229392189140496455299249484772771795724489044860144975488488445582309311386701053306474314750273238688674253295826263535564097287609192127959524753706773997744772985298519263360393940703881482091579856563268091151329231857450142500088066021696840795540223456249707565594442384293545241958717648433669257286348810288464493537725891357513668994306481728497336923434316569531441011352578118228051075273783187395679732125277508545535891465017401528855553699260186097033440300761939047738205609020558253557324672723566366296447792656472653279362670376271281131390454060768883095457456642382256685703342346305250680134007569678592264931521032457275875750781104370396211250128476462919945368100623947393229920671924216341763574145856609864612442325676306189468440138982383516593006764333878318702124655660387731885676250394618575919521160936381037195582382509758738856763045719357374110004025724135994309511316642671032352837596860815689343476814225482492578042218543948415151412336068862496965639200295835448490012840191594975440522297063827822701318058)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24502874167286566609022247913329664,289791906767859638938543304787067802626,24014897915335315691232747059418116,24014917721167018437698118224188421,25962742176372263093370273354126342,212690516020836410021178788556307436551,212690516010915964745421141548668556296,334986226631124637631780853866942960650,204721639615668693855384491907104248844,35537247862103076625400500556862478,25962752079892577412450068075025423,25962752096817538760938691644265489,37321971167507476194809173950993427,271182714549567412066571908728794911765,303082807254493345260005092149665469462,36348583901434320983125169118155800,351586159847331051444157930458828608537,4095599707184197724786292453279080551748174656962938435161155722578451444479229892598292961534043157272595702951010472987,34239153854932604072338688705664029,25962742176372263003291684005385246,353583896776796470836774495817057768480,289791500574969112473224703885473125410,11539967888985811650479238585124931440648105741235562484698363211690103955490260741793588084585696506244828358457959237217179120164770851,359053624936848659371365415,233962301564917944991317048532981879850,2703702151933648721566110946347,65688699906450275485180729639034494871168647249676520728822347082261128623270841628069508422190071729565441561646,167502038204720104756529083238304879664,2703962104782417766923493151794,162184233775764140360870569237741704244,244588337076025294740818795960720692277,25962752021862366931282220647486519,24014917728420573355390289171452994,29856964820279730161315023364265067,233962301555033768375591571344690517115,29856964820279139865504664390112433,29856964820280025435358374872519859,128627488217473129243536694396812028085829345481920,244591987909753951450929009756027131073,2931567749135250637747737105602,40891843652660117082052339804411077,253903155390880393044806541069214749894,9367666429272003402220318424856123448661901629105489581257,36347989616469513300632327317918926,29857420400348812579478538015904975,334986226591490000208748862462601467088,334986226591490000208748882253810767057,233962301564954213651331188547771995346,26449272401929003310474641363014867,23853846944154740722340333189534933,5527941436736179984166463901163690962859411003630518309949319730126977198538513138947887770400127194651576929951181542615,233962301555033768375663628940072195288,36348613544294975410161736666748122,11539956796951622383900400224562336985674354589529968372676638600921291783318896463170245926277249188762140191279138678709078343997822173,24014927624687332720740317417149663,171958756401406622537939819119653435225121128339906363124533574719549081581008192935709938166868154632194766113122443817518208225,334986226631124635566015729183552705763,116933333969600480352173641170382078465030152787172,271180036964461581656105927390750479590,27748455833809861944499745350948072,25962603507745050016945417319388393,2744207168562173014554587298287595617522922,271180036964461581656322212317681587480,1595459957349382108992000183049648198050710214917854490,332937597488936434269849277512065419683170848172017432113437124580502235354409,16415090826825781324099216635502869290706048302,265862394982954168886372903193915430246,346273873026142660104196315366110074229,30994037522090575153807239197201820,271182714549567412066698020513477563806,34888101777375073651259213396514207,4660951431707867741036878411073914129551405425883134131614076137222081902280905775060066389994377425637709216,265862475835275876673440246468148991394,271180036974392908297564157524103140771,271179956003212031039557772898600752548,212690516010915964745421159140854601125,354244615838900884223001227105633670566,25487001078328769653179951283396977346328110948072362814884359556252366672483754283430727030929534200362979122126237751204604095661970859,334985658634503496242735626774791329196,16415090826825700055800632573953440793757128111,25962762000337853134059480454010288,108524213413721979672592350405842613943800015459769,2941499083746621057438617540037,366235420873428110923630623622854932007293859200961569951771510347897094983234961162157801853316348757285026917507006959196411334,1652330282778141128650116446139111173765619250162472395,25077355767040749266763210420548606523297195237710784748066652881814191710317969697847847717811440347064629723096273585346313823186949582,307070978079091239923767638855204148689,305741587804222453913786512211288921554,680960565339806890616960452728024346516045855374209577652502299644436521806945595845228374354154225943084299666429397,36348613616830967290882857672152535,3049095516132774056459739129932759820211672,200727545178482882498184913062997464540,45615424231674984270304577790787272049088477309947760153870318059694110819656769383459534285535224860350772603159730842605022,29856974740725743986883362989512159,303084186616802718602122595749840819680,233962301564954213651421278147269629409,497816840794203621312113485138590894457616112942360129586009347715777996407896900455061458964137948471277582073708338659630844289415576167175017551301285375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34307188684002745068951088953127217108483417248300989415337745380066174234237458592299777736118637998640841096919580806097216527759563095739168260556318232951446438539673349364731255697717630476904445689041225799258863969207756185695964313753439136792231226424199877736811697825960626298513876943246079318028084551808462171931301506871247534627836004823570165819817236781820983022677268027292314917059748604811226807709261135461903110791252307855249897202716793254207127258873496334322921274497431818980205329077773749123278262840456231945180652011210141961961913602922918376567150201426949558398964581212739974591790918248031325679942910382683083289968446374564977005728817546965424347451031783705808283309494084770568677257509678189239337965291087971771010617863584029924492464986970048950431670008359117035604600908731003518101833911526436689755630677430671065727838201519824480592368950411883150518841354045978975755257006100283703099684466674718838441221236633445200011125949829367347566381401876031047445375343033002741446433093274491930991890122458560655096195122194382100528041700601578145914004249576491044565583967884268467170195982614024062780304227436018642326982594177077128362405093307140857145079825227595648240306380280988129825382032478855974974618385949806614262718370310697956861134265277242583076199179592324673577836741765392439291311785809998538408915972339958004122505734722223171791068252894056272170788171852347245527869398966810808270308409269956290824270746505810526117709041209959613510511222331611835240680108668229162271208662535144200036821503487701923201441520315672001650697120802834359527946726821951878130581992480369413810164076962758013190404677183215741229596982560561620758896402490255039778303608176863469880695547354642202437761726715008546081428310096926469242149701180530595589190665088068616470673237455026936983911440774307732841517627755339602772741576631145169679445066878137084414165997437479532842543493402641814324929544713671767612292848938547649795590444863817534627651622471583588158208635548415571948176049547128082033683242502037160153188648597427683125108193145463451230385851839562987786071027638127704995718567678376909048154733978575597594446946417982675893383778441278306625662919271819434016225415486447676591003310025970463945001346997132415835155179461221581667333061659817784676356237376053588494181176188974274592197968670656869319456051571124848754188258199467248128387132402307781850170690241305044955425460701913867921523255177649651044128487222575465883221400805381735980602607945953744092238219984312614567564127116272226385185902483507559934111575018999762844771479584334716016948304717827479093898395887455121848780207655022340322959487620356909727330639921758973270549869260137648166527216115774313416522999467100418566574010595286184039822342196818662642225763193604073757466148225650920096816127372222395906513313540299115280727733813758001029633843063392509405247330439817570989766120356200313553554263911267906877139249874037746184728282283128808936165799311267469279273985962400353245855337983221921135117499555651188553116220760911773870156206457935463891436374370245021939121219438092819229322209223113613301723291110837244322076951953)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36997412994931793837440328041502221,365738052561115274401864581270030499210179080630187257939470727919740100961256344161283070854058759912421384024856299,311404794598089732936118926275765436760513513636236883139588247503173196101459135721578102436240163405857222067758909053942732524,271182714549567408672370972777689913070,927990703253169466154378442547320940739615716728248049,4536115777825355249546074101490,54455112777958980425459,27422946905149826026989546490664692,37159692092101738334143883918808821,484814970777868088527394550,1426203646406363384273394833143,4179584210807202645549156243192,21905774902143333542426947486848761,21905774882800077508576728058009338,26449272401930184010183966302770939,23853123972658047252902510973785852,34238985495089327422095739714639613,36835133924361464179372770690438910,3644650234838854561045811730177,24016086405474351366305971874010882,3169281252668745956693143197443,2931508511770089520916028692228,23853846944154740722340325673244421,3169280050826692261144004302598,25962752096817538851015081432749831,5427419302761202464588888020744,5387812481848380719962680137481,5437272044353652465894066198282,32453905642403350847595833983244043,5546266388730122256313482352396,5427395123654208079483262867213,5397655544949697129464526444302,5556111869978225804651614344975,5278660957928441062175480715024,5358043881839388128300522247953,5556114288125048972284382123794,5516500206867916803487610148627,5437269626206829298261298419476,5397713584015876623325587445525,5318272621038750063339484911382,5278658539781617894542712936215,24015403015424558907461287150884632,22068687852418981315028874801878809,40891843652658051298917663467378458,25962752021863695313028312264906523,305742966998171982208312261200453179164,29856974740725743968868964479964957,37484250253795169691344663130609439,29856964820279730161315023095764768,19797969284462789248651317559695137,16226640818596233474598515771610914,15577564092362419610404890259658531,15577801776853504394489991856002852,1408686132440383591784716861023696662642585382806493673184148725636574652073645029160547222204580376888940666953856340448764328253221,35374988619123491063346348387079974,2003795266946496588842850655980383863052071,2003795266946496588841817638312256127670056,65041908008317137881781279712488697998690440288041,14274088619335996136739946431877354068587583274,163707363317855402327695093332853109212567240611627,3111107355559955679069518691112433506067271711544339201814341906159541068853008256772187036964715832890568276459459360176055737489196,107672401642208914133645998553317784974322143137744179550033711,8018640125299105894187100786000127076431229698410331537694757281921987562592889690566905975218995791380191024,330041766593454182076880689,27422946905149825990960749471700786,8762981469831269181649889574098739,41945072953197184699051416328705844,15745110173908939150254142969809128699843417909,110355506171332270396523925940045996997198638978870,6669938462343471475432667843990904493600036108279608350519,212690516010896621932307325074059073336,365738052561115274401864581270030013542956024197919528073994022040013440359546581126402757900956325186350082722731842,2996126126580656327900074649764079902275812540042711670179648443478898404174675124044496721292038891656558143273301022544,1053717844979177208324426795761812552790788022872184657,25962752096817538832985289760184147,350923899094260177253269396172833101652,43833949981591875098453,2996126126580656327900074649764079902275812540044147287344610929660764316392688747782360951575243731348925267373876942743,3066773748318356606450709988541390469689778115612837692295920130411527936448342559863635406134324063210862244028529739110058333149093,13087275447227279057179974958413373253329731993951369257550743422184827316153121190617973732219025741758543214665849717995549159290949495863277361151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 637545439909491754386838179873887356238421805137384774367370419295646562899303136638659642928557501436993532914625632899164233090127612412097759325111180563520306558962277242590855965997684612924354239528950011628140922047516049075203573544799413176297891940777952561888099676104005596516430902033009796504178025500037938080411903308706787200468758320423954667351314071450202340516665411583954838025752934042748730223825747890359183206288824309031731492972877728295919163483708004244361852645569255432033780151282957612497743820463987976809306335627576153305748663487418362409397067264321349915541342452690618563491099757553588462767832287470157888184589662955115617691109399538263046511494440324586309930878447589204285443422211116970355193172548273521176847768369967354657970399658923969238131834219508490765693716442973083211332239888782347079009005296782032289097155770927172164017189068784480442428267693415826444281423785960563901906541268024287724083711467324389445838356226620315822913335238543450307694392187017231395971615356955840432741727065449164435848580875845831420346855708625572931838958465606828914027760185579688036066734639173251784970328274031428198602675909793751653422267472186480628144898174294781257037825793662754962373206388448674253344166044661209018098839793708086942253270676464573580792177946827814640787358747129335099360114825952327713369121533233775923985990184267395749532452957059252816834481861069274662005252951109640236763007094602220556885457751045471605731855099686759403467532963018011654519170148662282479401065042870131729375469083797048421129489898053879922115054238740514904298329087396270811404538610902955808452590802744554261813449054711427843768237236673157638599144534869939056453665506849880532659474848837115267741886339611602871909411367655213210841306141700930053044883334618324766240199801915463728712118140933256866269765130557951582676466946930507758991468028782335986302839612500382256911527132542217007914882067152812519386165332314554998578336321515920028344094619654571421571982667338583644143046715082721238926451363466427337707003103239465819978992603109037997288349050780246026611824520045348467993671204751468483281080035790769247279342601593887175157700309890649846120204186382863431524088441452480738302051113535353045264687991762209933850729832681701701963693402411362436855341519705145576193676608134943255752324407241955445414297632364218806626628786314318275538457232952771235969321195397666397906355966936604993473926693005896356572923039214304331100701431086384401211289594967508473176871329023737493863873680627982472347591317959253461535189195570952695429789294853364874660493715253998098742161640849819835063894946364602412397992144265466993105606421864210691182399503568756866983385912113499831694925423355098404982489779901404555389228397748136615571812022687450572260715014397053717907809453807746826920578293014178537177478355380827009306339080495201772691890243231426987792097802101591178142945538711690965209353966133747127746743327655980994252003390028851235564437611840331684641265419905952762331653068790468264336872)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169280043742926342063968491670,44645758369276766894758860018314121697482653558890695425564772538526332440594958127208005207672698061826254018717,122688411807,24989711405600417246976269611571362,388070205934956382462777509,271180036964489387983281088936362645756,44542201954304300019425623144569120,2901971893439123215611988925883110001842465,366235420873428110923630598980740919838365804328634970613968722386923769844683412658697083755696108073505847309765855653497248034,43893184654028370315877685861259574,25962752021863399894898354881599823,38095912586685906457213099686158529462746261692124166598526450086915581382598939304207931017886521419729611742369134795659675,180786691213895330479694563797010487708,271180036964461581656322210144965106079,1481023850745346749501718801246537436633505,567673334280936517004429495535219644308983147567952775432047797378935353429606569423168292088646085902060310881212842,99063208363,2703710616775713404783830342061,303082807244580152652856726250561214894,312791155741088583963231112660564939896830003191621150605134787925969892129497295589362143125475221720817316850145711,567673334280936517004429495535219644308983146132335610469561615513026788813356781145270466911545521456286445097556400,8458991859569199624416378397898127769064318464264833628577275218442101275557336302924352838732685309798095284,204715715824799277322554703946155956661,10385623761770341198625959405951415,20943449429899613887279740430876422210313679556218531972480669584716027640871935670670971285334710183043274037498949979867792363202124266,44706472274588392446732252219540018729341823970789783486839373460484445126554476708105059766400604276468606964951174015457771,4650379954429431958499010138443931072797304395178662667922654509143184395090857535539820997962085274191644728215140932090,478597906474481399229114865877548701392096539969404940095185184024561050982911]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3077978084629448694823246701440722951750811943758951742804723169674349904152499214153598032490234178465536883188887314821484837900753198817429637883695008988419083542931348840941654376011702254186427649039015573070627719179126926683286173653165576612476767135055465470862091197082981967217303761706662869174976866410335666118317664463364499498155349338575901505336418815249890612799545183474587666833142516554150119616146573860012989803094600421924214014775583364877184106595961900408694181999949505006459062656387701646145203500330034186223009816670772294894638337746389884550952151193487282738989199899605247531817085148577955002917856707842404282184531658619378832191972581512318459244523951013313592087975509212596337222276985249657867171344953572697110990812678074774781854984572851366055553066853135449644426803030137162831430871312569631073047337294986426465953614312126423993230008399624518931321537051494442543649374373343778517508316526414717827222882716962646897012015029443861687052282138708102069131226488422421833725648568489134631625916936252212407714720392420141325626910366886291208027288165005966971575826009785102204531426120656833018116315629871197435865587389649693107672225619629048880420218800080461028940370546715032502166389666515791556081276851473381327480215918851236446390298488216130479872610487664011981099320458320301209820973620973860238789027889265531180140401348547251375074178443356555992365443115138409434419037545491830579818490502133835957048096441787280112338790638694406457891539158014791535084130714514575374710731434840488527005267993558091168364929062378362757017839249677344812709405446753644103908247947172291933435748182162834768316891622477066693699570274954734278297539813595416133908228849709965566373556134045860188174874390660287478131530999734192640031223120935030883815037527007906747239543250693420818810037464255008471690315403006392847500790991789818476753346929291806205355993190914537572286878488241547813993683571435879843181012354440410679325942726171263573775199379224176506098699974808311824866489356844324665125086097747760750772955661397131601106714871902112058671327040666073625574047500839101452720161155843265687689658967428684786597958243209738408770857370316785001788660975221994063040212711033350783490404710923319444102154165670280481629298326358208911205530794005314554157847213752067943083941181393124619599704322667939628048875268207197577813569727002985854487781420469189333728175368311536703935058650628090936729065768678631705176374708165642690076529843482410750099151253376365878124878318186498635634870032128652427553135670548599343231341568207025609370549576519136266236451839799942810066052431633981785193448961281626173471890709587463690820587310299648420198992770459422443685189695874739365064963506442142658705291577779073652410260112895549498895539737359629659497182308498819320)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38182514128550852534574092525707929553153813372682236523324902281820724301442390445119635837226802747027147037325,212690516020814649356227553649929001620,291121134763639718960558638954847083160,212690516020814654078954333288272796313,2177945404801116451703865372547618703940250,312791155741088583963231112660566639828454242299454835274564695030934301094015504813162225013837776523651093977209501,312791456391284432074672906650185047855752257695628851963934535417715494580600848676440532273963043273185203379608222,312791456391284432074672906646701417476829618970697418941966548901155350634923381602237208557788172822790966578616991,38182550829014213233500543120116085645689010943399435020295197569377499098447059285641120685356725715934015232672,312791155741088583963231112657581000478371283338688857116253862885367155224713209284719359264116264738742116596947617,312791155741088583963231112657582457576383994230388676852945417050468233888376536991079284675927602178540243072948898,38013280590587125437414959188510103401938133295205369019877776850502478009647495900539140321547180222696856626399602603563683,311404794598089732936118926277952821008930702333503368090783852726446066134002616172793229740384290686042034878176839140296989348,312791155741088583963464748464836468792438479517308192959737508616809087136773407064580554660908441345347917881383589,312791155741106502741788066679331721070558473311435674390107258688852064206897207428893481564314072117082076034996903,38182514128550852534574092525707929553153371553076255258639947278777478223734910879596839242324982421062382885544,38182514128550852534574092525707944376351370567020705486069071683384049539465684899460904510393141313132029909673,311404794598089732936118926277952820984486270617489535055562504465533528201384995448801994732750605293789459281016798666096220842,311404794598089732936118926277952821008933686272921826810636785019934947059043218909698013826688933469903393835158914340550187691,38182514128553586764915194917866557198442679938874273253843513584919855806463642220247604887833216944744020679340,312791155741088583963231080063016086180954756474774553893613098862703029876021690452668490819907587102418062498962093,312791155741093064273334999851084072747999050468633853629135396341244931916225016096863382022456003825493770162510510,11489431010514627418328894515575907853197396854643297620012687205590926674851838963145828934077043637998180739600536394955254136971293255166784019119,270789515875616857663697651225774839100925726565691231173523276442995818747130174881926525675278883272091212825357678248055642800,33055360824660260945275592190646342663687222481163480367794321632131655850836903248814008934976610698032732141082154113276593,33055360824660260945275592190846587374232855132415841115923746773408069476689687791326455469673001196204532402986660036450994,33055360824660260945275592190846587374232855132415841115856340324119337296871052114124042813429045088562067665973394442132147,33055360824660260945275592190846587374232855132415841115856340324119337296871052114124042813429045088562067665973394442132148,2562385147831162818449655762813248438943955123942207186768848214216907551801449888811954457270615543800993796505798286005,1508504272358124693928937127638200825951852697490190722186920247669943215300684697640020504870617721562835684783985768267257785457334,311404794618266024688047603157146296243665942171349363732208452736634940404159732855313978543536434340827511413689142728156355255,311404794598089732785812200980427494424009414694586305991803878801043209437977099012390622957941195408111123736018780013384014520,311404794598089732936118926277952821004856630380834395918246961349627309811899679385461357239112009787333272278650165727930194617,312758637222172162367385899424401401945475467188146328489493031408395489472928188066257224323430470268952663714500192018442066618,311404794598089732936118926277952821008933188949685417023994535277873465210963837118994411910264135275921021783658217944538782395,45367528243378641100755014802756723650851023046234079767603282129345895056818929710850882398094609820605106033303397947513532,308697109349924874073584979985055659099177508989615156460386405264667293482265644036783172149146046215703272766772147872958880445,69296061313590883423392272404201616736936419205607374324897658143680027931317966448397273792913271662144340990656,180786691213895330036846605238414875330,1481004571746467187767210688394810408147651,13202983128245516506623520665225158532456880837,80354307854042874266981993065891284620928771508292338894510790,350924061353539424318362089001740212937,24015403004543193477223899436587723,2562118756124034354113625288084698198748633957151355623059703638833751374219211873488540220298689310403944056802269101928942644861654,24941062413525451785301021374187039515607235855746268266929641048673535217658295865281148356169649116112154074625193327823628276900928215,116933333969616434252208668891460359412122296523480,528259996122553125859839694090074859684572028957901408817184348900,23853123972658047252902511779093221,960911027232220818239393647272359377425656651473591017,5120677323338031513768032312046,3044563282901056126135378585716192167772918068473058388227758651471143551232149447228184461556866337329093680753703985811106453101295,29856974723800044570458016686971632,354247131343001714000621606652441074418,233962301564954213651421284744609405683,11539372890154545958110026418240355608740614743951748979058875720651723481390216085974164846673369959710053144312087995453560395677925097908518099701,308697109349924874073584979984782252783025556184791656077144517001655125698541914574673577874130808874986605852020286800158366455,1673820698309403215981077425667476497564846330656226668640981247304837088157917640417773836679656195704430325046602360942326523163328042867202808,2556573416735792718237904991507372284652490927052940922348076712297338200783168330025913288348722762091449182111051282295757874502429,2528846719794584568410808156037575959340360295378605007254338717739554003651632968563040828879287840245090900707821276592185769302814,168454522594313793689762861424449529390306854804255,28559851380101300345947727454018336,312081715910130946148630089019077937725930897701604288725647961152807502837265614252169564152501760977799431943908357677900733247,13712109881174476551147556562304144680920609323398990961000803427450428887773340693409514227290591741795365526689831877315800045052500746385085274944,1644360053834124854685791491456983064058691,2528846719794584568410808156037575959540723160476370688864536327609606911174846873651928108704746219082207971516325517732886167526234,2528846719794584568410808156037575959540723160476370688864536327582646964507696233857261093617726588408570827093784945251782557277069,312081715910130946148630097988721122160496586913654340741711695969720888931797158674706963414622729273617550215773610448045317018,69296061313590883423392272404201616736936419205607374324897658143679581905512332266205554965050192612616795429828,960866084763298995719095220484887620528316991672523720,2556710155088741225404619874071534767902831558651439759520844031615544950865073706168303961369281295070670413923271245596820657773549,38095912586685906512283946413461662320059924035840367276080073382911072108723141812740471925235921257701869957487775851846650,505888127086948606270150634925199164743765678761659702022417942869955265118797578970861140844518925970856180815329357482778129959808544664438479143729782270869956041727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2716238939593661993340291518433812193051918736407566741988498360949062445822018725890685829880950105369666848196267629256602388775616135836139060626472066134365252262006623592122362852385512382510125934920416933449337054716656587946243221249058145346660916564185891995183296624121371716338049326301523024659134332944818279570487095562383282793274705012241954675762581546679516664249762482164470390802032954535517294171238781814593775903828262996202195992789183584484039025558884254780492484341948780693046676878490951878300582314202648896191950559871400573219438909846190511357400455575507864441328516454242385022424427860841359827143080996941352970111862114246915313074163038717429188487483875047358768316869919448976091248846880528876938542824113219581227753116932101253303128981719982557717768602982844408689170903683329205257814696519050195203451409197638388297149653459382047038288438937403022612245524700316299063463818537170773355692681997189189926536834729724268605042432992750912096009043301563391611035714399108281100516868005266812099458918460753123765747312993903004097789961081125628241116457443067157039317373096795374906028920134062109429377761965566706043406950448889876004601693554823271621738529176588378621275948640574038070135744845809089833644396995994515249479417036314401282973552467024059644886745404165497324235893794960339400544172314835674200965544619486982519084173432917528724272164214650621007404835011562912721682387518859179664147025061765049873643566044649472605326719619789597044456905234511739433236216835563149889337900723107994164260889130582439658499180448243647799241272887504875137928370273932234306704608371560178785365360279165300098989860411202774655134234846124234179973757677348903907031659375841539061962946194920966702256524850959008447114889349473732872415230152649970627375517252195215465120335648193625917281379273682845527259751563242828568544339245375178911600057418966219669186420513549915402901304643426452884051800325461370484122432240740151304407132371888773225071285713680672681407399241681268637771506646194114476185016398264201354825284511414699770864153806565560787901904130955479141136149494734369137993491862164402605609272042957738425506177669491071065272019140508153809201793364503654912173291337683626027438603226655970322778729099574353350562868442380572635880395454668460958428766813599349519243380631271443711867060217905263674307468691417872755676864979185348998934189164417898065278083212184393368065277284224088833380543055779825504455378585455498045893999395076950003082678736554882998641732788285981900733029540689107392988834918368933241846388862883638306178582797332747848827259525650962971908309940799576069514465688246399500941246315795232628755796186684682423191808886090480862738406533520307184129344031867417724925630487645560462716068179291259329677024549147994761096282849879729279509633916798489439168866941463375898335639264932462523914558712458029505509430242026351573646477270400459139915338365982741113050621945975772443670069111694299714564263884907762097981649)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40891873363220765341770689896258695,116933333969617100732574493059120497116948065426568,1408687486448463321464088473395022033619154984424859947338420730478809816827762549659363062957327184391483683753113685192429535337609,2562385147830997679828976625768611804864024759198911010471122224145013559593515590760721263551343960361934960759501069453,20991059131032885808739580008966159741771772741857607747278977117092197507039384080976750716675631247857555491906358305987726,20991059131032885808739582196350408158960470008342558942884200389962230050519835296104054860802911432670365909836444660243599,20991059131032885808739582196350408161944409426801278795816493878843155091122572200888141165445695294029322891911644913441937,20991079307324637737416461389825642894200307854338200367484210578836500207636517816852858012946566218146901422140032519609491,20991059131032735502014284671023823237672831091280459962910274987105534025002674893497272417707633501759223751777317747268756,20991059131032885808739582196350404084888517339370386405992823571205907947583047964231553588522012723907766383163032293448853,20991059131032885808739582196350408161447086190391492153566751817361307011740781497286224740647501311657271391215248902036630,312791155741088583963498123262768234900455685157640977483874461220791290826894468432602169261111138149159646756183203,3044563282901056144605971124253953043086085106979545979581698567465870610012750298988059061924369629724588171179775219816599272922277,20991059131032885808739580008966159744258388923906540957961528544491274468260330282158920596520221126844460973285162547780776,334986226631124637189058998297473850538,18824324472458768444223765541559485,41979636580850329333320710053925866613607977645446921636700375338709540541262491662615726130190373759329870570658720838163646,44715231907040337173695,5538028350021806768271993173142757686147852752304641227218771268452689260290569338805376592976844683786620319347417128129,503645074211795487464056784800705206235438388859725923263502760980137974849886611942013450202003038500732518443097286,171958839053607333563840767032629378922186530577889288469705840933076074214354738916295583219319974404703466211145590930959080649,334986226591490000060922708293792308426,1243916223342608793889088386343862223129507756416364118727794015159101290795640032430358056178019449081584329118974646458670581982303871215705297,45600675622578395651286,303081509101040876746742897576557944023,271180037053621070811828468729099590875,40891843652658051316932061976861916,674797538664084470723078128754962135597554137449950890069525174413505390702956178449070853575559217417706949713173726,506638763648454975133303978295193218499848053743556273617533659570568441568481,308697109349924874073584979985055659123623432675338218855534206192350938302083668795719255690116716181314316572136985395481124068,307070978049389141609337979003818417381,1372133491951551531699563201354615676214502,3044563282901056126135378585716191347120023908172151888052934698297441270514938506169825707997396107007830599188540165270250895547636,204715715834702797636837746145348459765,27748455873707955892749851991153910,208792056769204315623047797327701578233725672917155925496089303627719017237483852898211395015375059587950848591648074187078002088062618803447,555406625929409567760572181243700776639736,25962742176372263093368073793871097,204317183291600501025185972024244504704479068047483837914994007600133937768138196581215640922809038690647032175791301595652671926010353130747,43162700886831130965938108897533182,47371563053654512606463,696967412583814226732186496665067318254851,5648984399470853632936596523756439558197644974751530532710965524417248464772552918742376313056417757400411539857943403781,2341300877963998888197227455792690379529478,117293223019939310667490138593108784160215018872071,1742442458415276322546730273846432054680856,33103031854804450847416890883317023,204326359647132106887512751852037678381377501888981545905363110566713708150965912108819061752532649471132487314910401081403259543854916934944,18418567331989838239479334831398179,14767376979867085314798589668498729,348932653486757012514218377358037032235,171958756401410318279848247704042767292457985962439002893036716493371625613730084275033654597988372330706790779302102431963389229,33103031852386599208192030580415791,204326359647132106887512751852037678374657174003710944331464377436472602347019047241732408379791769752515381602648135341976506713342801452339,20991059131032735502014284671023823237672831091282269435335730803293547678220958832987921839032162683771223762855390018116932,388071239078751689385286982,127612784288133923303524505246169734471,330042799611146500409761099,1408686132440504643367843137582360347468409796256894323399085043931959148425443043757922903459484013716507118467533324553205842025804,2562118756124034354113625288062297470116992231747240193208076070725264886258497613649215993901711954121553588733157810986555992546637,308697109349924874073584979984782252783025556184791656077144449595205836966362095938996375461474564918878963387283273532685000015,6453690894950104337862061853263470564676735258361720673148327944976740252709813386804921872106966499536848478195629280137010108976627266230715738682650989272403,24941062413525451976974545396958195270355901928380451214323305743327597626862866355834706117496698949696087063326441936482334399661186390,208796463228970357739821752603286899261215191867905092361829760162051549863168040373121560048620011779567060714435312175781724141584992279896,1023778252741565632822899702773044171239086309555412315,16458891953818143569227199245740157480716049756,138253748573827632040485981406441774442,2416733410593332912086616513899,552514816676287322310942060,446099678294150901181554029,25963197755236404044468907309571438,14318020388176185384215104365935133688061861231,1922010519275993548615007686744275989667184,5358054767337447548324912799089,37682752606192001229685666502048614838692284988880866243828769178080689675767392094690874807138480378614877563047232294460786,171958756401410318279811538285531255784427790895714704418831073741108151467508713445842932991983825456190580842172568037262204275,5527941436435529788316165475692196633994543856030348466745703616982335010472003082493382955354934264519507367373855366516,40891804031323239267053499924094325,20991069220411051460429781132179727684607205179143919803405945698189967214592388970844381199490225614554380767920585514786169,379773847114252402230165855848685730721102503850627343971477256498565859651639999882978975451353600816208343816258279163358715258,11539956796952614038469370832712899820566810049124440075133815068210133744946000613981851431731147013377080644131357726378217182087716220,4549891071638355204385110300131858758770990461,170452313449219585524500724738262700507286332544407330443065694526205565808274748133119985421578470132488237484509900726748225854842635132287,24941062413525451835739285047608848616761550880216336349140676906850099020054824202446212947133309309876569055159418671632954393249291648,24941062413525451835739285047608848616761550880216336349140676907402265687744736456080788083130558365703331410077472136618437434763484545,107069505615490646057029528997785546528875578533956164713028994,1408614854755193598402102834257855909270094573236264083551911447369103178729063691190419457893766109192942047235265139430395428022325060118355331,3016268536164266604342101360234427708220789828257075797380,957920064176400335405481564922562188691585974896369029,774433391252568585890355976876847000423455392430254263551217535720765651054067760869680073863634751809388758728209437925359735996281862534307206,6419089453585306343652545531211782626066177590483309718793658208442572981591682009925697047968039352520390116040900807039037733047704957101075963272,51971345130627415153769378501096572136975740720665571854498942721778079557494107136195171518493641039720945709927528136256627419946826183360037834038666,7504896435317329875586276905452459601692799140836636565977537381899316838349069093559221819322327637591956876,14318020414759203727827894992865140775942462861,16458891953820091007365321505732923084446473614,2009142084206554078047524597867788462300559,2534392059182826191972950375822665221709795418117576616109899362583872901644849776474086041526335607681539526547689183865185125899664,528259996122553125861043972448402215669221564191593622248404131218,13512317973954253048341842024845546895613987739381207116952861641048664382000692145383861904087813016189131557317021703623008399807643220045029547411,921591829993047712885147511673375922489412435538744578950473457044,22636060504625674927611778955550101,3891085565455005854683798071882120860571209884847302436289195473341350173095337369,65042309421730711432997827355417605669197547937178,8032388858218151860399957738626460,24578497035674366973031050379464211115725820626263288766838803435949209601778665620522565261283453556368813949686230067080666888582307230,37765384602290782157746104018447094398426358626388256113348026787850927264360623124482506230531054873074319540446521517514148,138253991962742876746082888319190015398,1649435014891474241479480404381145126827381938869253135477581473295848013002829506733609976878618877170343276420490841020829329324176915292069287,8386791446458905734865920932373270029564791327996053134760,36997412993723163165631924589043113,3179240392720226253803887205804,2608766838508201674616624490330320515629938539731551940378856653691464363561557425,253903155390880392306702568941386440114,233962301564917944991317063940373487028,36347989618887069809970804823989686,20991069220411051460429781132379976469224790499376595271827472577218707672710216178712329346508607202562241307448360554307000,167492788663277882126284260367634308537,626776343575528235002228377428293713046042972069636040600967660399170832515693816598608844797137398530815625009405371,372204042496676520563914927684375879100,24015393153007870083274670648597950,33103031856013376667005104130006463,271182714549587963953205421798855548352,2562387610757402067555720384500197065281599107337341409973929846556906753399608589630470375779628144443644121590735674821,171958756401421401447090062065604617819603338151301546511384493154564182628966325179222373793244128258689418827830463218701147591,2727403084962364701915673881366354912489885886415628907795750871248656306146483665,25512912536825775471960399290606400936110046931531453303987667,233962301564954213651403263748223278548,51022670073284440457300980022875214950374047767194557163144117985160207833,212686783750385253642010752775200611804,6344158341141041899981250213555056648177761893292200807872998309014267949112975420056183114462617324044527994631631164802811813916690758315970502112,204715715527662235232439632857025093089,233962301564954213651403263748224851426,3169243775968500050368572726757,94535326080627690568912081104946160110535690242961040413106045291119494825792559427401691201845090566137036835949985370135659036449962040806,43242790587904332164017820275023335,24015403004543045903271312713063912,204715715834702797046487874998929104362,27423036036831769076487460338376172,25513157709174282682218376104739414928141933905928956340706802,1341090718917225253559579579713458222581403798155468275,25962752060549764190503218990456309,7405826668990339655455143555888901741899178205972399234551,3050580465614672569824460447226,1017796326450663813898155357799849828476367701811502589,167499604147192101635728553459038297599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2829547858323111614018214994980850454182232858134147261711114188025634472727444942659752306809668030918653051317600292890017063387858718552370232686856394190944759589830743416195550898036619548387345530697025971152077288043391687175311054425813270469769921535278553938370603193517777211165352042189367744681491208937318216360535260576714026917903164518889734509407419979051210043614513512509372628505321928098740224117704408738277210123478612493711286878903491892667623527525845089257869946831137093332931107367671049342725357720983541411608271562220952849251791617795594910572773976188743759735667310755554616280512374729920660202599507780925004313518692915066459567284022186104727246320340250107715195351552225424171714945299095871606357939727741355157145345922116283072355812683662621639958087982996915052512720432524414739749013811315562931777689827620862638774757099927466590269474096888528233923819596149564722603025300295769874760934853320245977797094520833078359254452875542727674165639600302859791169746518992442146932036694364445607903811467891758762655754517900607636040875183471985170888607528999069347029430860067691861319655479126527480801253869527341053055862625745493304029940086292638247814848534947408086326405883529673546335752307771461845806724673962793597080694184526797975787368758399604006853972519033626012231501897400983469037437007205162427458523110327179623669198100976413083058977083200500013203168369149439924493918142086159553147490373099565070990395630782783050781196013522658836749088585516997574754681777451632771579213697334656602983968390192561378468669454361861523575026110669207604386135350457982250595259732163638640809128259482579752933957032204083441733655641674625063725032380555590070578703916105573475722072454658975935569831103108354388892514290664868903061867600155196698369727022707563145193720266305591115146440681501772255735275961056014119806509732175545499704395149463497066090070932211113778305210342958128673312402274225501432283086907014602722097128268320323206147609331934944113115787582627262809977740851331327792825251048899959358797093426652859112234186227441459717127730305588780083645164549422143449792352628562789101453987975723145684184523175822650691211241689234885175773469422161054683257360801294514587736453179142208540132926228962779048936239744018757546777475356628873064450272306306587035478580228182423673732574281567593474863642670475469937615342057201541136695956226919404459932207408445808619387331513790657561034894333357858793883991493009542058564528323679982360733768738634896255453498008455427911186497004411636068149994440542614964460624131407181699149258287023379464995466110230264082083219288279902214309741818624824558328242922165807651118959546280519252181925762851297838399452410453386482266549052462205689365059919216284136609104277947679058957698335280845204073028954012936674578516602586919769023195336471903059437208797620337926289099572796159158024158248789955314750376198378128735801692422403566398613293475985873592973728199351571015592935939615847206373882883465253847507727357199587721047188253972365458513511963117693204377138628447527934296843031044378017698623238770797871376035046119671616135680367285028972022620246238356305667551195286962394981764705934534386973550540542730981653697173232244561035205654175940933126134115306497288113357233636926696386493038873031701105797635708400887051580478965149271995249431080480953290993016800872580224844839081640068313610002493791110849104521224981342595783484612386763794482510681897475363833648691928701719809432)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2341300876746955265890076960502016124558849,33103358709663842742498945082859012,1687921509655585485557559740870208957128198,1644360053834293268940765323392111930023448,65042309421730711432997827354532143886484421844505,25962742157029449979516414812233242,29856964820279729855037263354240539,1372167394161493036162101345866850445041183,14274088619337862504664399796668290998189956655,957920064176400335405481594633123131540712572475350576,112543654968936352920353586962009383450412436823603,25962603507745049944881226211434040,36348613611995264102502930590768901,289791500535351403258168309819045748487,38182532481025284979168247684802154964872324241356335276179546446036691644028976466764776087868119541386672447240,334986226591490000060616461312054796041,233962301564917945434038917296322027275,265862394982954168886102676221156925196,233962301564954213651421275933482196749,38182532481025284979168247685530752142998567539581273752674891957124452742712130506220758245553470232561195261716,4961044892675785362607755592045693937815434208166713662963548086869781,8386791446459307148279494483589817672493698998503160782677,40641473009621571032888588079564367647874733614913221836709971304481136499,38182532481025284979168247685409335337234459472648807383498422025459302315271371786142519969944788714735869730700,11539962343646423257538425954023977529398116545532949534288783952532333524824835845003632602817750371526809089910156943160857211502174160,1408686809527151276554983563562661493675385043766628488251066657233895223981351827207616505720524792411748609644911156890298648469487,173429444869481085653393477920990144231119291977942344714551299401802268994662852623432656771301651614405303845359316137633537498238179975161,2896651010323294239471376854391647592816637,54642514316592025860075271071829581466629912124180214185041919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 995550263073123376782592392095599316254597941410096864557150393061811666563603634321201758064382390830117950321130362488036481419330879336050380594321211165844710210748189171574261149420447221694060921609599526317070261374456793614843511867451322501127301185041132208482884803906976132258511074829507598653883094870365161448901720849995211397750161961233443260807573680697037861596140121901906780393519974524779763297498900811056811102678700135038604186404928826706693675616302101979785395910801219089434817133290264576161177073214524796141335382979602296831412896162491266204813081989014616292242390178180212109197485979922659301625617031852252884972786322642714420695008232952880966902733079897644466972472724135774979421982337011425476466982718244354185547012820398957881895858752021059886078098673591046974045065988053777264782399182448171394494386852470240159267742890943897197983386162802559204213015796610679092852506855291315065749295720239228155498678057121560607353671162325310119454152997714975220814827194104865222506132076457576946105997840982490023847829796444296662040717415550530668489470251483234987935823792774756873025223272841095601366907666943811797211530581590476562393025675341392770253267342042026598966070426439060526483373011225339122485507727020200265773199984562414924264986058221173244220143751255756385746992294646056385203429863173935677282769497891547506714640508395966889398007414592776474110229443059924442022887421125725962130860183515348384893974290216571525702228913151665847970563085516608545334582327525905286979843551176259895770858973091578502523468889168848154850206736404655105848144955291641455233787280342393208654844668575109388380397538186726285849034358687372879139227825348509119576377785623299350949199012361754227741129635400588486242724515331008826250896330316542655983216515626514023740989861388692250421614344141013340583407405444914711764177192880477727897923221845156925635522894963324754402367610859097193984471116176737652169032952093952285739991712937919461276236507469886496740367820327353851879881272577514968908515748871545010674470941132789495175446715031486012669764254029426700897316286295393550391978368612314119500601026635946737341813835557505851449138942570236050585721511301009785268869004919152887559621257226400707368264925155483892672323770134629426654770766701800089476235046972036898506245992669471786095038583507850350453604173600062809880073997651102073558197444780661006847524284215616660357670455302017830327937000193280329809276009443428722270345227016744655895007027374378379317095658082921281877295112073661518493126185249669667986694908327882603224673948286035568816698833665083178609755279925436243920005586698822453895299177695059463477569942540569158984236299413627888212411176311536825681966067575154501018446845267861194103524058021797471199223326097125752648693174460723548541963978)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [58861759635148802806123765577677272310071588816921656580005631363255476228,1677031148742571843706129654745170036007066,20991069220411051460429781132179809172512249893044109887720970903470082107686361057540617814260404814803033684342866901574121,171958839053607333563840767036457701864671026336122794968879357191238875865296776333992200845997022038717893911804639089029915135]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9099207139773118423052394536720096824205439963562623115589657583403265533328349891844678093627901895956079751389653802286581892707930080629749788094943025243259701201977486531625151850750401668265605604763114360403108734492582299261506984958332235325044148043487631586977516381737192185004559843734030662030807403625937925873124306517475860425513396214222803154605637657800414730518321790037833791614275451444957430287580650516817854730539709833795782267806788856411004380029221622412138790148196017510902571978172480215268300389290763091103558279392331977648028443083119610575682186559011798752337596718401541517286108993326379794811071632029509564564543471985223612731455371485010509119980463573355228783808426651696485504460027593969223531594455310043396442455175757657659768391822473268957859231370911507911561993857185297968034664541735906067579345844468007797160587155253406332113464341108017255622202617745065298919330580351104895413852913124114795889439009013714889342361929734075330888762560861578301189585043590914361327289073364827995044466510552129272611377904362110706275232477886635631103546006693033969616952324615323019752396553920665707522097608976782674785212404739429767247899685721906363419858952147018528488884844042712135223120078724304346507547356772027307403148370637011774489436499513023481545481171075888199554702284685715829165031744148756298543410993899533650552771489201603843097317472075334471567413367095657903822274613662660687334185813905524788269447924211324467584656188383284389549163937354330470362502932256561922143014388853503297122032697531352274046708747394232361858192295488615984590361324792576109150729203777666250757823769686812855742624865772963689002694397102976447307080026552791233045625477591963064547501857598437399072586068545550682611766491345529975251089145078663243992099360143252448935931549124849036377824114682887373446811280050154484952067272573376293901748462879121990321182307184136979619510040168436094461969270330484593380097932134859627675286383750034706955741933597681505366754971531589119857764555747253642316355112537391551609979725622299339713213889631425148743029653627294428420700312564146873304497537131775056000994215792390005436797201139766176651580108255274132648172657183113126370956098107843003464800061537747765790404662617607687333936385767400458975125102625320549179896225634045161670144226948755412867133902701792766401353987175782530668320593209285961246450068908119124480052396180227505653894261312231717267346760932209587541088111296506015472150105200263910043362067494741899276295268081762163781809860727873139019997808148676424396908742767570824585018459609163758133264263081346750827595306629675659989178797269557982702693320610824263907171429)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4660953672000156857808623984961200557235391119705825925936216742114190252688962669853700994137061323626881560,334985658634516796935760783291291804185,904032306555553959090758237076506007704358698726203931,18217804213791088098158039824644806673990368293858644291536892564429185605005893411678945728030996328439515730301456525747759328184607260,60277657795739363728123366343910408499051502835420454546018794989887560509255000272716460321986236831815698588190,25962742176372262967249692041454112,33055360824660260945275592190646411922910417853690413494947727550989131600762287890646530563751888746996924094530164348789281,271180036964461582246708094695778296354,334986226631124635123293915403310080548,573829897749123158482543377824061339451883437500530075104729396431047348735840379646767689156129337989144095077016101,180786690887019920381739585985157636646,43243572981725786817421268131947048,37484250245332836636206585845588523,204715715834702797636837746147764380204,2744207168399913752238682650976444156224045,8386827364323367802919583376856981541105163936789820449326,123225023023,271180036964453118732646767208907842097,25440764036478681724304268599609073003694145704768598237538729154962546651303793654227368368004015444317995200837556157904829309635371570,3735402184815989857620459966010053619271322107108286734602503347367684036566458937,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523088725108768711719823828623034524219,233962301564954213651331188545892688444,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142836334461819360651440179951404425789,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142836334461819360946750234511236244030,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725137519179050146745305188851658971521599,20991059131031532993141047895909580374868592806553387670730894509064794603920060025936114718043607420013122552763577073246784,2562385147830997679826788073231149948104076270331224080899767396126073560048835452384114852410263259238343179628017984065,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390760992369375961828295814245305655874,13720489607212020412445835089420526775087322234149105986295663684497389278036985210054841658776601029115867439791788261759351259521983043,2562385147830997679826788073231149948104076270331224080899767396224159267917180848789355172773403804070754740945754890820,12357666999157757492665852949612141166197577310061858254162167186522848958427402947337727453397081436772464431253009484386025907427582533,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142172126141834373132592281606447800902,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725148818428370132261396155637489647854151,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725148818428370132261395993488109168861768,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523089455354747441840061595222873842249,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523088644058365714215431898322903867978,20991059131031532993141047895909580374868592806553387670730894509064794603920060025936114717881308523056694631424963452707403,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142171720463926902714988276421264253516,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725148818509479958799228270932594538947149,20991059131031532993141047895909580374868592806553387670730894509064794603920060025930664883098590367977789148580802898010703,20991059131031532993141047895909580374868592806553387670730894509064794603920060025919776511971118232022749252275774804828752,2562385147830997679826788073231149948104076270331224080899767396126073560048835452384114852390451380840301168671586361937,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523088481719853466276267084594496512594,20991059131031532993141047895909580374868592806553387670730894509064794603920060025936109400969325383393203142299710920958547,24214223689229844894751697565785215132841351953308809252729076616585320864507324244127741389468242380852391875541450815960512550223848020,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142836334461819359323238577846492439125,216635810912319692437556749184074323911346515106549636730563196259121787210990847162184625270007065675168316986282988067572785750,14538183172044578164313824373276154769258501339159385080600770181158712777379324067451833960135867456745260824310004995907280534019088983,198362920462170889377805906458912482368236355201505765398356595643066396355345045307219111230638085134021001730923255888638457391652639187544,216635810912319692437556749184074323911346515106542223322864448130027358852292811719295725625703521553169963698111575841338139226,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725140842492468141985513882867256877228635,136960402743880225647234060439975874485941888192571781504251419536005854958132410524374950738737873050140049875376425770373760561665888330332,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142836091033283989616837127956592697949,2341300879343272075559443289185064362353246,4660951431708401750024042861105569898726754261211292330014407796821464102143869906793619697402125105068352095,30994037522089836995798518816285280,94535326080627690568912078641569184169911833705022483811377724898089075900301925317348929522678742137419796985386083222206669624434575385186,94535326080626336726287996208981108943016372050380473880037595419652570234242374885792931690299529957613988126782594115435235789962781762162,38182514128550852534574102473933334831286509160445985696911614880160943220225954019124034294879499638017441768051,26444801136757774955756439109384072743084291394841579995466851578372480328649024868078091507043886908345204928434994474492599,216635810912319692437556749184074323911346515106542223322864448130027358852292811719295725625704332918894470066636184357500461753,29856974740725743986936139547648698,1408686132440353327348216029839133515388485406787216149257873798811082286831730808444952386665910852449747995857783986214967944782569,413050571886818516845898334253866362577620592811027265275690492656,234058355537397716848028850956315420618737330253393977620616951201945954659761517796168269717052411717390299903895986022443942890596842102930894255487432302200650572562,51971345130621832578009394632205357657641014645375886602326197990544897653263792000335875433427185162569055092722803566250329226247512809952679217439529,173312846941681960256644027562307535550787527559677938525889703817316332870779985546381923228323885171375835113499445855103591343,2562118756124034354113625288077977870896738153015238916382477692962429651019660838036533801618072261544324221861117496971233866130352,5527941436435529788316165208534917893028073348589083461473257653684633347061303846670679970046804441461260119593392907186,198362920462170889377805906458912482368236355201505765398356595643066948522044000207894457462524243051806199693552205276335057794940237095859,51971345130621832577992732210225295321817203874762752293069420173131437769272665753372717947868949360798989979084919655907544799648181342450670937154485,25962752060549764136460023461880758,1408686132440413852525475655200391213999063663210198198498522834250279490089790240082337656972221370323533471662408123336804297450471,2171604198344437862470698333189638444728121755639997100172571782639637028208405846741297079287,264596725629795508697565045578600597539444491300491595017982961303772773260950412978136063]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6689826265959496076470458563295805245298274096651978115022808891147281995753622239667203007860750618869121572909365985001010229053988382068604116129665449306261649703356833756028177563694150535417272838139295622691880305274945792587559802212327763964388273340768960141806350392180719539019721179876339356655743319912915441565721835755276065579546846563466329379091332785813119107174254260215089845092811484225965498189847581772920504917357581251862993619605356024896993558488379140398729258199823180221552600460833115812890658479897715628153188891978941516404670880797751628077984454165560919280160252275644610191835326025879029895538939336328444690320248322907515011998356919554739862114165733255307662588206773592106032369494182923470830524061445286289237408076440205466461594102541736681244348258986953751774154959558623066294368697389877065288039646537635750299403467033710430646783177029666939909771949230533793483000504768350461974916958205283460739040427640272184216345739060392973590444490055442018856365530430359864713103803505843386982263131902610407852049824101241977406521111984084535148210777598423362555586791299753435882426913276584439270623751583642586700742624539553406725111367433515793537961205709040352727686144587935950027424137100873490651827069363218633270106864782747403961083982303602470294538687820315236941314600607506776638125342472093542118551797266817225773432071691539060166142783894869872035980166234171380566267879110312826492935025641547326725019943270909357286979343972478774693812602258293389891305233391630998586285496592572784539805819725184264140159578857102573300990059334128931136733890216165793146408318114609913459125899826578647504239546370278957617055399770057791803540806018876174858637930741788934748360314127864243808980967326120390954696859920924964971781028549174475932600650291288657240177354884012598168167210844743134370678918723216474472086784466561304886740587728400055227913182425807919221985379853154970895716348004124445676668344748035071829624526530993072253630232417425451229795739678558642419456856150932360715006154468845332820500856824701293822269369916920349263731570045567755102866218861954962298257323081544183612531119642691012326512368948552660525456422743198134466306198494086137470158629055538925299793484934326391191624828347241578323851168679858956859881644885347134581338090825569228215646903936454157488794550007103519171260797600380257329275994363300156630651460224259096351510737705559661324481575056215872836147339369998546182438596427086212694050842814145564702626299885542621491270921290147222512870863923829313556293231725695245824389397232448422067941778424368934708153799982757540107378917811959605305207112057870983653768038271576730666149403237796276235212686313177437906101106125869729030399594965731059134022474186671947687693992337282668986519567918612637881282263506741501591404525784212940184678368865911760210843905897903660956471005108396753686924671531020785803426596745673504141748246637962821316343819604779151218153138791838730711482924866)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [212690516020800142246590349681066222697,373681555305881471142335101265956854520515895669643742966890755849509252322833406110662657669635392537799569954042892478436189291,38633489352895716800067213733734296908702183601741363337054551351740668776063187623435670675974921656855613777004,334985658624599975928146333195814315117,51971345130628159345751577938512008834387077632284445992307689693032417644732778365268815194543128316776838765828745134742656513973397015505672188568705,511717453646391563908470397385255044568372972901385782514460198297866398951830123186468282832153572399709226831335137846895610047071105837626230153164556264881312275500439102522527265015706749548642764432574,20991079307324637737416459475313636447199277605287467375728476127601934854393736923884680629362801004124300541854758048212228,55660832495929235637376342772751563969626465242358828536082344605822002443,171958921685603432344915636024229866716445061764773885480832523775581993935173871403343704380375896481411166040111620672830154028,430777801144490635814515941307899275450237966919702229800729751254010627224339158860272112253503381840528126164712802922502320610057413990121218897174701486,11539967888985811499168144509423583146438050328451256568235638512317080338713530902610285769269658539071067384706691737779585893756151283,425749668533895093678151296221894346280072968867706283423625664865250601784327804961000351376762666652739883977712926041034760767841220353231352402830009847,774434135626315935365985380884350437332954045386828124973358306668920098702472911902593787991297456488402012414166639921279281622184389247084030,783580255564612590776907020287256499559569666422419811131100031626275751645548938523979696296142373478949650546758040923653086450553033517540863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2726919192264257413499960400535363208045930719395465343463202179225712418643576774712125707755555699265386173815417807673624522613944918072864775008439570792418036572534483172486499489000127051459069747553222410284215749327446641941162910597914794266023904370599027241897869195958166489770612634391319748587720795129040417836796046227404388343370935724802374551516703324713710822220792071609917566512284516993238131022283184450285737954182950763854851983620143582616926726732774018576914615022546296825566335622501199847614497821939297884379285070215741372428239242185127070272897213111844261406303906012023381663050839921805733503396592786194239964326595998177292514133314085499375971279192961571058423170627610362154566949673680269988056765785679479347061913122544604061014846534928054325038404236647896682346274829546570820465297131957116888103037630649239567865262175206430807540068245280472776135327748924731760370403507037736866178340134509555162291268296759104236906205744114053735272834064629033306095862897397956771384866074779813810519063311445661241282628305385893685654765887994700822815103598239444070366215071165952752633813822010827524445076261270029712838307616647919927004207389240023311416672035255078989385356737683821801653535024769858254711680654361023573006905156692199632134764210633056805654266703031337248855670383017608472912938029954230451426425046412727011038549275405641582022293915142880085600954752565150402573041063940661980110483327125447791452907133726381155465984763987891200844510342463536847428079331244295407738235353892463248879457999612398666297251905700053583809227011110012563204668222159954255032645905710976835699287387984976101415570565309302985794322735980104962431255644341249067084400637487251269005895044309308087140587181392300183958470823194958518746793400958647895029377989057337885752893842771831936927522920762339409822957770423073765588042845390744017090248680236666828730203353628116603633598615869395507102744744884785145683433009544835063270905644909256311975228178620240278013125670508446424743695176303846865535851303421805367038726170324730865637720849109545147402675425706506484960375401097420056970546207922473177588383522392386635193925850141371952922180932739573462908210294795106007017055899569015364266821557460588618856744300735315329870747097004128828374920050887022123190265233936148124479257974982043827857607945106484878953276564826736954001832629588567630241944161698089425255898439087789432025086028309905879898006110112764898636392178734679481688354983000119780949447177585917441598934564639926508457867167190308644290246841510579580823375730912875044420506844108344838381393847762456120133949611828648440479942920745514002439670059365720671222996444702270531493432410737342518124781539292)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25962603507745050016921226989839893,774433391252485403090607109818239440349000750106018070773324670987299647469411280056427686629726728212818354056550855277591121191504319644542745,38182514128550852534574092525707929553153702809934371917695524020423712949073418299327112412225751930614946309952,40891873363220765035453339414570817,980516218044207988565208049474,66263317115045151188803,4660951431708201501239425275785345365441800865700548326465436860624281566993136573694327762350560452372703044,2444758685671766994305384023985610399950669,38182514128555773948878154871643685302524377666270460088888216517065245705216815639325895555464315572773326006094,7358112523893965298843184368153126037481818981529866574058331696178553774279406065842740631923279593652463439,38182514128550852534574092525707929553153702809934371917695524020423712949075412303619713338093280828297450727249,33055360824660260945275592190879954017059708384335942339148406733963263649783126823283976990994354883393720373721132439807826,184143587934341393301872207963647561761700768918720755788120138444346918913714260002610956697101914028030547693169225306088777555,22478465324016283362044947261187446504113863393398529759292009087444692250209260254224970299939198489749822716451319032424276,4035078225666535759921336937359202560331159073781230416236722877561539896484709509773913294675405186640048597399677019989,4035078225666535759921336937359202560331159073781230416236722877561539896484709509773913294675405186640048597399677019990,1508504272358124693928937127638200825951852698982160431416280174136089959741147217941388957262660873884227615463464259293862795781975,270789515875616857663697651227688683485110861999517166099122709305015958265920133861927674437528816144806133966866376968844191576,2218307714053053297981011158857225695110028181500044639509019711985462448732507485253952853495688736569479121204498775313651563865945,1508504272358124693928937127638200825951852698982160431416280174136089959741147217941388957262660873884227609417506923589815796606810,1508504272358124693928937127638200825951852698982160431416280174136089959741147217941388957262660873884227615463464259298261916034907,270789515875616857663697651227416111522603501525439658005335388807611237817323813539433752705393735195516256161560483547482007388,2218307714053053297981011158857234170773389275965902400040565342588395624974828167504257749876398715566833805650185438521126331459421,22478465324016283362044947261187446504113863393398529759292009087444692250209260165011097809428704454742743638435119853840222,33055360824660260945275592190646342663687222481163479373942847694290470460232059080922343782016918705497068197678665886181215,4035078225666535759921336937334758625938381650532651223358058486449762376216869072113997049747129504202385569458851784544,22478465324016283362044947261187446504113863393398529759292009087444692280141545295805864266251150593653395475434745133901665,309374030661966087887323043923664487289581712281536724383183776829203377996487006297984574806232905558561236972505360199718119266,28559851265248772581945684221503331,25962742157029449907472015451137892,2218307714053053297981011158854992785593167884496401678383326560094249964600520348060030441447480116230904245172862143392971957053285,40891873363218994148022263297615718,29856964820279729855037263085741927,28559851265248772635984466669250408,1508504272358124693928937127638200825951852698982160431416280174136089959741147217941388957262660873884227615463464259293862527346537,33055360824660260945275592190646342663687222481163480036510496986184594053968621859516787217323380033854177493280991370913642,40891804031323239249034695851911019,1508504272358124693928937127638200825951852698982160431416280174136089960745532586344937433276010917574763724518189634324463637079916,3111107355559955682765260526151303568997494242837488261596471812329318589719289780959992565287899345241289942905051012149457683851117,1774680562993722920448464889315936861481750651752854624096773703754725680832437019952616450211897882903444506319555523476755149072238,35537247895951966520913191889479535,1408686132440383591784716824287394651571576487979611013506710163588530394148344758492134191947287038599993620367425430003933018957680,1674876638836906516578664039430386478277603030198793628857036495199931528713680392522633668699946171595474878278783222374161734281073,3479275619725248328994404160306048305324992370,24214223689229844894751697565785215132841351953308809252729076616585253461345830725978895413896234290499236457516061438624589908908550004,13720589425351938183812415811013726030050124023388517407596842968677839083222469775545415013989959027740757935578385862956191107243943797,51971345130621832577992732210225295321819157935590295341730339518330586351310850108066597878036160661861900634054259443643928440937897254260090033252216,9339695328109387084874933621694129154330051132171261464967608453408855139219856940015236661810428186835658620,4610032300084323993865491213136375663173070896477781226140391226559358863745794717898935294805699449471492501928667096957,7871687354483501998499691075807841635354505588774858237822,1508504272358124693928937127638200825951852698982160431416280174136089960745532586344937433276010918386060108664256451282353688520575,94528345060042220781526102038435260558543970722313171186828668323890808428426063944847037376126814591796062464087816491208153429550570871903108867401600,198362920462170889377805906458912482368236355635394429849632571888902367949203715142732593993024176488907924237866243623322259799484355684225,57981693229898897628244728921087358913890461686660592986772483855114938242,337644682622688423273093164504631355267,5124467356060794516983015373870982335243961742116227107840068307361102147179702863357822566861624851852177002056552392580,66264578250501343618949,552897581957288587299824855501645164269649283982420308016366801237855050587496607280618544375186791971942169088993159,13357070245064216967171173185494872496838422125898333523317335280433442155539137054702852886289783802596786293044583353455131821135210382,303958660165636371364708953719440175068952238127494794640872477958355972833144707316667441710090394405799232372878712861121161206,938649678114231849847127205102170244059308462041250098129943129618576392372062873526168894857213085956633808159128660769524817194883765581767424015884986367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 244141633810567214618838697079662398199869214486201787223751757188202723024882641489246656837882546291954778566322033637252123030330988469344212248734844809667012091215452734924702028205777807488430569459227019156051602644622249580106306084666219374718557791074917245807343916240700373941942217330456190518344863245188101184142501737200939479234272058371058159375683896276942837742554021913261006293622057738015911389733762836975640594129328829387477098582314533113332844135203722260938057959629714825245537131037028073218516879213023044761293918824120215456219627287728082464549758216027089825553386922374940869854598225669239461917973668962109728571765670763178955061194699355682462661652064754157240210804353543132317988804482058273620351245598814201309143355617965629750552594956654586700164918943355757344652769634735567450371247661292211023777065690652167782759683418809901278619817734522887693780996462401078064783788580810855946501792664313301012690314840931193470854506258076059096692255339301758293607252735477619386015121244435379796351165199810815613572607769002776746156099155488637903822088622373963547567655342200110430272863757321533390214371874422582117749238111829057855093086037307611395159184291456414705414297431093206152639117000584698190596222532239544090200623864539912226224771726304774047518003853925331476966278346754916978108766818461566126103955421894604144058268209138409387867286341219298341985959324130911281798491315514197525214509024546323289749048823166814284418733322462510801427906145595609715035133199823245695254739784940835129847343358368045508221650497557955443646104004699702047733201433995260274569544159750627178841502598253354754336507281701276610294755003326201680340278770548197529663761325491562634504411949356227524448382015944142612988265056212018196300612555363611087946497122244652583986270633759158658851544110230059356281175408299193408762143312259533450680538931049482991754306190100728393428510953340176627944645377013276824525492435624199883329480603458601528269624315215372519181282423591164016767289877291488476067507895465296166955688968389076621644694867923043644002615089118153115389192111251703018824174441647493717333275056569877570642683128674466767701734918644973276781272152523347647461730003596393643983797624649725886597376689165261911886034713401657922013174869796953949770375004903818162169824888745547068720348780465396813476161625743194479245669664415959084131301405189907937767327257131588915058751601522380893179470983012958071865509504293587469992603699532221458485929843687859670302677201954658004953008774197935906299169945007328697652384556733581749748666296031417236124059478302161310053461415188627997332693288663667244032886903964717424309438373090203474810628453550947414397980572237890376740719684337937136841157265291665860724035748857989588107066152098649150266196158821630429581350824912934720330557360186065084045817678928727074058369911764921537174784457409566399235889492814079585304613704638983349537508046944756248861572791867171345530996)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [303082807254484882779267769953964795981,26444801136757774955756439109384072743084291394841579995466851578372480328649024868078091507043985948386117108680555592001614,8238815992434152771529925696517017321766588746099338948265925131535991866970741330764820698743843937866328447,204715715824816203021845010916611598722,37159741609703309695206128017844612,119468937972228535463210359072397590546205588302128351162372152568693643509456606436874776638243042653745067572514858634574425754378222807431,26043574681372147396584235627784586,217312732244537200107627785871079018509749570120267109819431146342210315295360734768105139289668046733127381159352081117115165069,351589567945808242166539005720963459470,4526148175439612583568310774159,33799048789549290619096496912416821436866663652670758710843636628646970164923977087337314852739034578847260487249283717900688,11539956796951374457641512621214603687534988965227808467394634943105127318278489978354097731756570382205896754266883835565633280023832980,3238212052350653812332205630235372207405132089423187527760068720520071745177999941737878698460507318247904836784113166748,119468937972228535050020106755317713697803985983175210881318306871960180000093892842348313921282950512433616959012094384234740426771620014555,978689539868496159129764714539563612966534846356653652339663234988078815305825548054593277800839102454693912620758336171128612158030162874706421,4144243841868975649230551912144802003109345203576709982396292601616646328157712490829409031868692517725615725499754932500253207388467136957119921636935597354330383563467263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19118125303660091745108739474919312452322853315354890392171761011407675898205463905505972597290105871349649818081195396693843024008059215667746459318558652468515363327158109813653768606358187683061399975191598197418911590929397149359643223168393063097735594469119747542802886335805579348256996743709040381495971954366443236205774621777315723660009828850875507320569371834366474366375398490582344275105163534421666401865488316941730522056775604308841405255004237852965481962847741519612889755711794419190234296208111762106961632783301069005605085250235882430825673178203206725826066487825223744964487881494998851203642147052089364051756049356578953729559355099749325278345743870913556337230521635978496262976573255128557700166771003405693628718552001195103719945737447958933172329153983546274107122365939136263159335658237045774672855397880044087978506326568809247479527440049285341837773208844330453756689352195419377181185228144729109946380636456892184211352062921534594195825175932174150274487269272080490249956637194450758427785284759742197174943599370273577709450086179523423723347288879739519529159827041500735784606403302566225035965932249421891777806312666289230764786259856355242919762268938063816795335766803559669276587853948257265135450616088872052665118712999931666333846015030262497119525410215208116896331115624807366993617850233454887500894535724876548956787658041133903305809280665856289854946735580946991776021542615435205879777703532213991597162481532008789632019340185140219017801182702143872083692040436342757915957639238766255055433213176563370157003289968810014592711772434060497750409121805714600991704386135786674443716289394748241816674691731598164862495573723776567148558688238532126566534397577267340757123139530885607497637542151134517495670749157699544211704213822458420184477355055874914686942670179378773317459033579119458023680166401370052481790408629988522603361283953210464629088534418454542739905480828181220177436120502028352237819702356694528513712785056861415604010754240763996857054223829679008939094285835752481021457710832996500464178095732417960589121523700313157942591113307403609145589672043017721769696464422910137863900298315458032802971534386404221658258673230877480406639236840715197143907748856609616967018178909624948349662823686344622781124126181601133006455060907612828156645491573145639334924133953630670834219497131102603596599588235306001023523722652913688701900355373717206790761486499601990391210340752198688324574647361163135495194929080894666356103389063648794639933461285099148289685846930712169798027918756412517831380430806528997884334004686361276851554921350081575797811466776648322413679640961068580981372813508409303261456372323605010289322998003012833944914919220891541090511802108830969603622452954645174939006451233619476452165390019446857106839394355504)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [119468937972228535050020106755317823848453960736896197795369047239755714759011907721507968481548009607806385372743287268691799989762849352350,371656327743759652920514312304310087690118301968678110098838177613081968592197862725850995116437599774874976361383983469983541922,45368204070283160756887520219479431281937968746478156033794094222559715688687145980954793822097944785543676695223639461702363,26527433132856556030625428522921596885921228658781358140695253125203450368276414364487331875893942445018093182476211869297501,1780225902381964550167621772815552709228637045942451340461132956862585649586321958648265475474030859336603033370945332404210280541076,2177945404801314537828400603937417380211605,14583610592313053594973157562904994348697116047243473536624767730300428067313056239588426945476460678772310464899859920002126847047478179,1780225902381964557555949019954031090254427353023205840267719773191023398983003130786207395864722900520855646910640969481562334800816,18392333757718872663164845700310147359999252429973692320406042799921479289723484945305849446963339706427142041595076617113798955459436253856161574752004386057535338053422371180143081270271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6646139795220980294286298454853150526790104616423530847005221741969767039329596110624013263734211155448729530810028616976776773214824995605096802815287528273122747387906715978411487002312068249623495268993111999488772870221589396773752608032849695693111252840013343784243350332050094939765702121204650757891127894484558418356703255160618177926373430666178752774983674524917613435005380425160994888485553001645501288928401621151996636732982492526778241500153266174927251545314670322798234146393177213582752513288302158709898920083018144694994781195908563512660185924237035739148266492082322703937667093052843764398615872075308516273501317241319787848569362617966986460521069723169043706588570516100195507564441299984016687081179818929439501237823705646799956149792255775542907015997223011143600876445301582734786365775408639461906652067564706576525552586581877835353046681691542312137538944318719707781633191060336587803659784821940409579792710557780522841999897365935854036327906598290353378282661081344314444627333252021436939474140812423903962315370945815414108888001580287267773613221503136821784346804655212939605883374678893437571175079240040218224826014343316292548959760233628066263951395626835021551468676754126731964311176801578605515675219678319730839671298610956651750070861064116481453308008795874422538935152586173226061244837620940258372324541040284908432580111683585308128890069877849050781503115202010865407992089202461381555010745499859665300100164673858036064624376274095682701284414693787396082804589332465911422943937469117800973492625264747581075019216696419725400593865121078941819319047850900804343583298858368800645614728334996928859615281570802331285203918437578514652497465186918964243535917739313742031639252689711283515319984258371300457803362200696857903162972435975826133110233891673118933870433161354449168677047622247184391690823682043720271337338941385655282790735787662451240672307890410872493713975537461853186047490703013280476985089056168299742219823952494875078895672432381602482589896461966952678380671980994887312241740242947655429050068669715373369901339124298931317170648445396025834599143624097459102503313699969710006233000787819483155118749780233864284221083262963126373229664315321507015039881931947103079562884856815445450658195144403970221850409548232137291516068512393046726075526004883606869681784466414598858541580895797568601184810564758998010703214624219969522917752690286472010318092371463190390159243433231205957410191266901074931991479983106613337211687803415246420400514668372176044900547288374017121684130956405801428546637403129987376093319864419497912757772689501016544989427555284335971889546218842270213398228785465598742310106779047302209511439061785183755292957382957094785)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [395289557171710670450708695097091333911759288259666446259774013735360320456298821012924645808167397247047698363821409,3238212052350653812332205630239452744863431232762831874574051002442052722924789258498729867769601933953220553568470281581,5084117238639342385668598431426421028895372904210253173911847535049950249201141026077984413444980831078168876733283020142,395289557171710670450708707338705287316574469526044945842826850916529077226883374900300463520520670633844827658235311,29856964820279730287382827313311153,395289557171710672091246911984918897345188720230912894339119342362493216159593389694523067387988151228248419142315442,217312732224360907754472207801511397954042626697508328538864009230175155933584392891930655622070452787199969964720845169075793374,1780225902381964550167621717746939436118911962460900749658419094676513488651729432443957797717313191546914810050597044706074041626111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2816927312998764431823528729700770073732711432539908266340082978199933730773243209528025066221710657954319856122362450620504343055264060552092744920669618544715183629896371027469009636350870905982660534767415004694337011057739014707890410359887948255284403477539846379065485574219149827201152556971313436207898048791011621467381269297228344576746000784220555428726774811638885573719101249845774637496662108280165627426233905297377490403786049080178822734735077031642686510213427721083416996722427179618876569802382100838731289847854158841740387044509450028220718042378905760889745417871126089421297920917636110831798607393961856302502900799828331530469188213119888596643473515394207941171784785459651386995246800942815946607058271124982879763474843002741758595129581882596578050289298003506016591619952771074168747444372361284477141143763549358087941950811859140885125556378948712747205888744463084859119623703534761239799797380135778495048481161257686617651332164158171616954686233740155997832444925378964185934136437901541695954087102676005883642247415673925361722062635296142472999084803424828575067485056017579857474990386923344961825029234551459958077574228080589549805302204335575472458982548936017723687226396788915908223894171281405375136850738979756290844530773853739266036456319620827819009139788479606858562212391233733424902571803614846769333583016420072585632065699055083195720180531629432536562916486923629378959012076675542346133646290607813380181427192779493468400393361215630471478986777807002706595840191674543863119309761296560457997412757442063258893347883705771406224467640448482041819740912902436377814756522862165780860409333278609427893431800918525028864033707223554119917127533755674136638392094826982675939808525081968682792759517754296236743360273238068806306300309598433347763974210114330405688934741902793532091689519941501115926264874556104594380346051223125201521090001549379211713321361453490801196350560869190066932487136220040633314389190140334982068815292599490701875122808288914184784415629581595488203165448438376504762330811502368531353114688726609032506530382469138722073055360118855126706231048916093970477666688812700270879221252659518392606569251635277393802539466499497888134911461555444729823645949326665506081365322253971249134263013754678739490667309713494886671854899981435206693127687137747022897020889744520823316501531632418215555456553305596724075112736886384820662846996134200749530074117961388781297347043038255997109567115839943925782289947784775335346719240621194529632873481640266511993978454385488838688196477667754687715884897136868099432636243988880376607753110806530591979531014606923774112834691751775744017338728797495699889095954868096653818942247207735097504429640261)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [22942255921712532886728644575916836147015630883289316875922800400623941916187866523073596852134025721437820859446557042912842789861568268,38182514128555773948878154871643685302524377666270460088888216517065245705216815639325895555464315572773326008192,41649088418933492823397158350278615871120877178992280663751662955417120565164526198472550645342767683489642217752256145633153,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523088481719853466276267084592080596866,303082807254484882779267789745174097795,5890273409660319543640445099727680294390906197191019077558634160003782841856132887301121700359075234834395012,2582562669242649678239882403050478834199768876943097495212651186127755440812283061956456412573178941234757933886204915589,173312846941681960256644027562307702469600940008890530619602087057612858122481475626623275796165616162350834015753588854814257030,21156353388898712568528845577199472473698786184264729741896182707894673781162557446867841235450243248143353843958433395617671,2582562669242649678239882403050474357804973965806885829042552388034314810046324176063964568084433800364558749784522993545,2562387610757402067555720150799199190018550959918481784450098928889692419188964636986241178458042937881343018646487805834,21156353386435786164141116645789514461123399578713028667996191447020630579907591283060421024511608540500317700316715685097356,2562385147830997679826788740841186614449723856029650887429998239645260345628216654366290440719425377398915515968219361165,21156353388898712568528845577199472473201462947854943099740800459747852941062101296070493518009779271250194346945900020084622,2582562669242649678239882403050477839067628834313380916718289415780195513239379757497986651332272052481037837518151724943,180782877794034987967816578432097333136,41649088418933492823397158350245241073684612958954858449592763703626453307002703498942128120220545500274319709158147363024785,2562387610757402067555720150799202173775747866450577719714747994613502203331285245872806022137994379392041232886183079826,38182514128550852534574102472961904041632049728356114482063329505742881266661282539511575585976785911192267894675,94535326080625659556999271392990143464864317548754402314928324425603517521749108213740640488217770763197618896622553829707945049997998927767,289791906777763158809924283651164090264,20991059131031532993141047895909580374868592806553387670730894509064794603920060025985118702680408482170374978453352543793050,29939322512140481817058110910050204,38182514128550852534574100484154721969083508271187127632922374751675738321072049376955173619806785516582637514653,1408686132440353327348216139987542925448041841501420360485179121139742762381308336795927994740466487148965407298807511650463238959012,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761235778103082422997394082876207014,20991059131031532993141047895909580374868592806553387670730894509064794645826062116252270857270346589886441759863959539789782,2218307714053053297981011158778830254031580583812924545488182291979515305042239105532835863486174421157137704418762530850935901630463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6153687591067624701209375548863502380506059327906676356109512285138400425138237076950681250585638779755376370183427008903728862440315008595493785939127608757588808822239151538114357509601081196810672916140442835947126958984628167196984186932668757494106734288413166664960457695818175860610890653937006420266996602905041181040519422547996925858225341232190734421549714327542817990884490316728578066399364738222013999334170453035927775357073320743686383251399442652058719435117613950071669623395838114338874224286112641385100865160897655740630103021650764653784537685121135301328779922335632534717477733844537574879839155761261712609135407400580582735161467167568720604404467504641391797781150340551199646556290366389206034313081052124628035880463129427441789303902173713209522036930596723904216178616247762318424853555656979622485305399044296703815099793726289231204806916597998077042779549743529736188745911297776402804112972397164899450984088477038776420221398182656667759409184652724693162562882067882765139240962833028219382243396250094076208786246769847178756691849826812429690676513337398986298251122078057358048777073801921593144401593167381904841204906869532814458454433167158451097261695008564177969787835616686257048518484439909396175016441036440943972569352551375688523414413228252602788883657918818221922449083681422814659850863051870671933565503411711620964118957394956316473490877780048235201872088000378281828725367696258530301284974509087503240691334175941566933207120061410416675053142077537263337730461276850168112690535948992441454515187191202029236652622109513657101045627582486816708905485974354549448325149970720325456899062960463600085202950890336799801199271447403214077308611286902864356692792335141115229010977677573227243407849789343770344460117007290541460519367578866832592994308947339423325451594199338001282042490167404198387900122577028682455699387518601124071230523263331242959476735133481174879711315007523269942683839135350773176655704169394976692908002284609025694849171387534400284337302172442728889077300629800186939879981585123229122026164802497297315122185621716552456754402387084615650803422120654417025137668890709752124648365822131250254278186736030254009796778569257612535600614636445642260799490580293904672945958968010486845762905371412055733530837507051823455962503315657150763374973869750173878896447918162519561138614735117106319151172459807705608213549592177004865971988639373798257337632840051266586189878496826164979051546662543181582586801241921306905192690018065903883900968532936423589565444260458673375425867996991154656991583434939815499695672542988075855250174964956436959436102147744841191701093184336935156034298067814061316525411852520353283145672558517325352558437982808400978392988849424677355662642015956394597601802927442086861301563002738461768695107518251176952235589238604385653148425773954413957)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4035078225666535759921336937334767080433400616905567864856276982404044083971432627025193537634736687913834782526235848768,341189332327903175313655422036898207100455521619125584061158896072011050507325119813976400862223246117519644933392680910275588234,1408686132440383593016480658316802711467904371429233260836053048922549895454385257465361614239899537085541235176502018460128083292406,171958756401410318279811464363291282430923512332015987666772161368042832451246817173558565219766644556993250589181482104531300599,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660793428505860439965110848565519954168,38182514128555774482887142037490010224580795784829151492616021062874075002985403884357369278271560775444000256250,38182514128550852534610782053307795501579279992499169566681788137256080719346783280175552549921999479587750392059,38182514128550852534610778569677416578940555061066147598695271577112135041879709076851836375051549085350949400828,38633489352895716800067218210796884251540989636040027165618576606664955012879852428354726332692869188996586123517,38182514128555773948878159349434773479947832102163922132511061361980434506678032764714380865834352211866251538686,38182514128553039885472179589882835032590650764692734377080764645522600698724585442537427859611328795328221655296,38182514128553039885472176107102470092032804840361167734629009796515164774281079358311611162386330734778023784705,4660951431708401750024042861105569898726754261211292330014407796821464102143869906793619697402125105068355842,341189497622158576710943570598282265284912307682013091631016633756008320387371275104117566306760047066763610040438318859051708675,171958756401410318279811464363291282430923512332015987666772161368042832451246817173558565218437010913016261682869196099225235716,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761560385788423678181465247608582405,352696994632603820068235765544611390412988080572982441000908001770233968961990829961665219867863711886653056124947132265418305798,362850814313222038548137184675994753584752376503313800529120207265648841915380572233540126140217738661912057141651491048971677959,360143129065057180286830139574292523405615230921892104654930285800204875794476640961040151134256664855176323537196995373357445384,44375944290193268202327141839772987198429768420247708068562950150190614810297447923968203218504635405571008811181910255579401,42723304368217646704947353569691059598858756712837005020351328162004600332206669559405230192405347193452030781119351859818763,4660951431708401750024042861105569898726754261211292330014407796821464102143869906793619697402125105068355852,2582562669242649678239882403050475849592461642979055298160457013295604292820192392907377090372454562396765926424091668749,5366550819055098001462670260284729650700319274096073279603276935198264741155743991151574949152926022296746825496643350798,171958756401410318279811464363291282430923512271285351798627487823195914184024707166788449794550468778241270907698555089588433167,41649088418933493080280202885363550671442324357099855647354924680883303400251535329500862189891646910981017403331524310446352,41979636580850028683145020465783241119581207535826636720973493855609541584263014251357216148568511384447829063090190873112849,1634154887905450500589391323773651754910904675183157527255710056974119317337415127653471614802449538204114500623115748631360063362403479524061458,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419086258380467548366148716310803,2040923192165817375208240852639307297894562131156358915115789355152214861632759982821878264722285210112653414772936401377044423880980,343897182870323434972470811725642707978107535816025400088520732365555377838538209361928431228206985744836373698154773566405587221,312791155741088583963231047463975444977402337588782358637471956187489397935373477471536196226648407146615411902099734,44045416305798143902851184185756601678515566078765567458920625752553411914679292251055608613284777763147213331278985578000663,6344158341140360422118253443631017495339252677684362224332316835733714154212750257332348373342346315848052690250126226163382043665300948837627703576,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660793266157451927923200077194772721945,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660792941718126432010737631632296096026,516252576647920610166177955167874824653952221271536096852449180021766880066303663902614947036901638527320293365913713645851923686645035113307464231706276123,2562385147830997679828703219428016413593270635524894350958323637227822788406090189017103537767174774284486842306411999516,1708136490334823385982662574807510719927100396060644411973334808053938805274075566294609025837491638476094417339206003417622224417053,30411136949499266549467930957580698982054719492627267311174744350018915076066892943029226769682198429309150206584888638943518,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761560385790842120368726235274129695,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761235778103082422997394082876207392,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761560296656740849724177238896783649,2562385147830997679826788073231149948104076271236181075375857373595875985193950193726399022546170675188966836913899155747,43962784309699362827982194772252505298537015493395032306510044653345321761234915351213147042818404952132868763569273534787876,43714888321403019603375226531740216158601363737283426849278301354916209019061136578143014008064920120723417725266473898848549,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419086268052464563223127404949798,3712296990905672186214347040720300168707851500564851966696135784914403377738082366139049614347228350642304746481971736871,2582562669242649678239882403050475352269225233192413142778208866474764192364041595559659649908477669237268913890716135720,41649108596454904383660103832798128086536964749333532186653175600958111678758109294550761286740338263192111840410943298318633,4660951431708134751644552747345270521013483067196966991949113215225220721942892129327897117333372234807488810,2955837852689190050628869331760890519145672845862891754483529860423012800843179229019499681228125387159846528046631594363904311013676,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419066451339838982281750330323245,2562385147830997679826788073231149948104076271236181075375857373595875985193950193726399022565977715817532921312285143342,45284896247279860319460570751451491516965067531039497490874383903454607203734321697407297894807014555982524972778988568162607,13720489607212020412445835089420526775087322234149106047026299552642062809721273285718323111201428367945448146956331689702805328357339441,11539956796951374457636581507596961265042435379416019779046247466657186370952079715341466586445063913892867948269053324897485906390397234,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761235837526622750792816481674572083,20991059131031532993141047895909580374868592813966795369479023604497538676345362186624793121161136309628629923334018434183476,11539956796951374457636581507596961265042435379416019779046247466988510650331385045895831394033315350375239608531898886503703732700688693,44045416305798143902851184185756601678515566078765567458920625752553411914679292251055608613284777763148246366961511822373175,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419155592694664544518521755906360,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761235837524204308605555494009024825,171958756401410318279811464363291282430923512271285351798627487818258797395313131732022582417075335649435718036929375456945353018,2562385147830997679826788073231149948104076270331224080899767396126073560048835452390761560296656740849724177238896783675,2562385147830997679826788073231149948104076271236181075375857373595905917479080988492854222280677286909584890437474300220,184143587934341393301872207963647561761700768918720755788120138444346919036319895794059745272950551352819589476951732794897314110,24214223689229844894751697565785215132841352006273734112503976060657027337549281633634349852663975153033789809355126040218724997619888447,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660793185037717033630801423604960571712,341189497622158576710888526631498503568642102657670016563516258093186331359388178224261476230068491436334526719635165647946756417,1408686132440353327348215516064082185674125412526369601934356380207176068262405175148363441307270557785644028962088979945281521037634,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419135775982038873500754087358787,94535326080625659556958875710234306683227630628176034029946859251379351497730869147513145336888970173564815033841891401036044592745352900932,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660792698259886545990621172480335786309,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660792941638898269496455279640242663750,20991059131031532993141047895909580374868592813966795369479023604497416070708839987006660792941648801789810702293042416693575,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523089455374554482468627679621259833672,20991059131031532993141047895909580374868592806553387670730894510069179978309919297725142836334461819359323112455066693513547,42723304368217646704947353569691059598858756727662011276813776864529396160705008002205448174534027977884861250333801927782732,11539956796951374457636581507596961265042435379416019779046248372828996058676419259763628242024103643166710738138623420523101666658070861,60277657795739363728123378280457328626677080956497163313627936591043788607688520059183450522372802054623940686158,244596856143638897524850922959207248207,21156353386435786164141116645789498159861445779284419456485357341782387901914704272641088020883021975548402519055841840181585,60277657795739363828296666912530562551813798217799426021381660812995899249072235843304927841071560098683960799702,30493768945598047624336920371084795362033270174340439543118375730146862483916043597678727925721019453642135339609146574090712,204323861139017340738826488551447989926789645596090878127846295797507947826318000074333438594506083376969435122003711232108301333268061598207]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 376197457776254247333403181397958759768699968716249290120447289739898661588586055518109083315585041204608048752947980878235726335545402423270036003813988788394075155519815534917581660724141848553749002053909417169987300808119119081503847274172410503146874053091002528937515392495017641352281152010785439245394034665787007139827203455546573622815299886907437094639308653710007914226336826138447561655458786385354775980061523535306803439204429640171157160167764887423698333741977027448935284359165594159859411756287285780914278267525149547214433353884662599377004003247549952819688401119595667888634199287814978881696288446446223153397084667423675405311150874124105932291151735999579949637045448956700549672533602163777677841979141737435211020101884945011350279841197181661553066328882468140025794678612055661007918167591049946099816228677066371197801200239362332267620598523641447962760569731503730527566105200018060677830707999855171383759904385720526664050650552390681654554404030353620640111975757334268601543748557851941706541719523202772806203719078300119889000362354489366649183917624524214822715203098592470417119783831101867864042055209032854222702551746865190833902365050744171312856688262507902935390792609999945892324908438317875493292977088327534793427706463147009906914461973345921260988828729175590590428430122592864187534218156057715420591543420627194638295893785464133618955395054262645897261101129094582941826232613746359074675102579113368935372700245199996691684962095359324903548402789889074458357725327110505276477937524107104642046172632147992137622330115235121565039266783787714042046859782733542060243685078837306893387069667403751484955108529345033179181977369796131897678777358123546781963185224149682894522669568746903672781782105817521113494174831301252477498850721936650470815211866488464632240725259116173924846350474662156981595443351963614912654688528659248870023672273714986526330925305317681320887115793834384926562999930916507998013588217414500812268174368090880656069438753022195004083610988157371331196244406764334252698603921805498174963605087678567915787930834338199136934484009146611598433950750523753831744387635897909905134853743949802428748805521588679869702797020194331048093665428945912937911681342708284720648911561692392737336794282982454220466994152890501987974557475634845031341736450897458637822030008419450478409986467464263845395564266049794744736196781518608199400982959130710940134399352227289573749585113129016723203005480699268884419235263800979470568162272142202693889733690396591380941667780403992473005354890933464123086915820655880567771958190565194253779751062442679197772510974611805348830393295008495870803563265490478568504936232990425887466475570930741376797969163198816387095913001896311555563997433751116399665736088116084829087017815505023284120140258114985937237532630811235767294222630417760377807665560303500621044618303287745039723075843204179574266363543208760243764429435544488038991168449846622680384983653611603908889740710369053082978195969503799047701219052105638394192961350477350098440641512821903834465241929946283516162125185251590164268161042932108471526616429466201703603645894325467871185628)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [7358112523893965311071370472721015936500707790258718996750691017211413482552763164465933574349555674229355231,308697109349924874073584979985055659123623432675338218855534179232404271151443874128704168670486042544169894031564504291870880488,233962301564954216012694589358972908265,33799048789549290619096496912016356466672619994172047359340911926424032739271701168801468405125299991906917566135497069277933,233962301564954213651421260540050715381,2582562669242649678239882403050477839006920431431326883252056231191960547406804543777607291293152914676697078605488960247,5009569941120132083181889875931678909125025241350399126043400045679204457438154721002234575964786971197420460,9191202165521533614590512851620899843564221932756054592669197163438692097156440211896573140231055380578421998974064926039272444005427551531757056942,233962301564937288689982695524008506287,20991059131031532993141056918752712842819961239554224095522747988889127680245394652584354921337382146367606874383531624215536,20991059131031532993141056918752712842819961239554224095522747988889127692218016065599111627261968295979397371404931016274942,4035078225666535759921336937355128985701726511395335680242152268060277060153528434620358454240673317200018936520685761535]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 705249001203332645568046010623593572683907635679091054515751947860930241131250134348727007339482781480844773290676977247762422624928076386328467912214186148235971511424320061282082357639419355185460552696520603230025433238970612116879107601753735575263893750860727912490798165381123113897764193210897533391747015077624042484796304474112414555264804914184843796208523836771667094017663146583298145159843611591399725084723545114445220451987177628655105692207663963726260795454235540595329119613886278595272055872203547028701835824260268142968522897937699351038177681629927686246111035196576038219621324529432624052777868785324579546902323526296621860905929603677698088159839792446385976641335571909740381833978264056793349467265298682974445320150235107834131538668569018697101196277378596660573295603220238584897152015691286883625475974595427596343225227556914855884855982389182365019679609989059733239888076886275303539246130133759978285947036489357069983919644449973352116590141818469997902316176117673617890854634777047137998920389719444791449890886605042520450498188061847361041069886867764487253180850846395454061007429604040587612036525620502273973439539757489126679301005182375372993547235851246687449422298425871918769410351833665881979096794969854587714341624596368494795721322277419445894656587298484904602893400969002852222432231685468095644999811273239028650597724305373005179373960304721750262213984892500408893895042455896598120456840862333648947165556038531503183323002941415799613438531878720839561953244810887799310882300556093829882936266098929195847485698062725219749439990439469660010869889727266620020319732194726863713565744383927533308440289359437585611693987038875476098905936265698408119185714160929006502791576749200436544571736999509231980997517850025062086790317037288848243267972746969108520259418227898382270763172304104558458301950476391977357786538422672801580292466573315917726780345622873004202859420982013743318145578949089785930319294313094037758478266563431380107132310079896762999914151883862144508899821844769897795212530036813781790331561082191379962551363930299850439882023600854491294000783459765906899682644508317527528771408720914875858363468741580211910540647329383424735161719128648855498413601354290412955816504629243090925752867973376839647307414039667836213550724513750306174423005318431283397790325393651772448470566484659357026503235869314534405155454416480951610513729444411691932578370710034777524429164260799988300876592071230426863845545920792360124515043635913155696254950288493752207436602239136074511834447125721166604913022404374140905081740766447978380746901312620460072359988299793368885856885588668009281606544907865628112284858322249248434354660619458339977121238746388015033211292967365619873972808279055378140543098791385286633711125232856657331135482921224985)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1121990783520671989023980260737971674083743972863966156816746771811303212416890506400286357661447156180570238434912770090121321824427155856143415,171958756401410318279811464363291282430929977716214523539282281735968294886879007642880342008943399246796700460716218900853929035,20991059131031532993141057465665571396303857347578680130562760619346175527006611930173841421435471232773521416809407420937292,2562385147830997679826789241402025639474236121881374915966970242974087967559532024516469008590641014159772469964524598349,171958756401410318279811464363291282430929977716214523539282281735968294886879007642880342008943399246790654503380514853854753870,20991059131031532993141047895909580374869382045436343205478794157222692246933472612656291748895170000662590263519364320965711,171958756401410318279811464363291282430929977716214523539282281735968294886879007642880342008943399246796700460716223299974181968,20991059131031532993141057193093608888943383270070586343242263214625726930686289436252109286354521942895716110915986058753106,2562385147830997679826788073231149948104172612968303613950048114895348174674496168537144988878804931721507600524850082900,312791155741088583963231104496506690993772485568677438817632966777987083395143165092430175189825021449891192259064918,204451227295577830261675046226688128338565263661080173123252919691088544989295691032877225590574478201104860128873707028449702999,171958756401410318279811464363291282430928485746505294179355815589223854424358706274427949965791077854866020982225192295843607641,2562385147830997679826788073231149948104172612968303613950048114895348174674406954664654478384769924642429584325671498842,2562385147830997679826789007790672266988332949418409710407930570180898416491789662883260031154463117507596427497970971739,2562385147830997679826788073231149948104172612968303613950048114895378106959537749431111300830908835294266583950951560284,1408686132440353327348216158279535500316845665414361945843147231026575881307000750503005718234152096190236183256987298224235333399646,20991059131031532993141047895909580374869382045436343205478794157222814852569264061444867597532494789704374046026853129499743,171958756401410318279811464363291282430929977716214523539282281735968294886879007642880342008943399246796700460716218900585493600,312791155741088583963231080061026793235315609906126058371737809282174570118260416372673134521326295236076318817891425,4660951431707867741036878532490719893659472358349503308084007802372509343039625853298341998675895250963248261,4398207114772507280341700570816199238953661562091878156759144915291178812357229489928040437425281663652831125362505266311,312791155741088583963230974125208769867550645710715913548737729638002147039986616318866606550237503441378904975193224,2562385147830997679826788073231149948104076271236181075375857373595875985193950193726399022546170675188876745129874011273,38182514128550852534574093521143648665472490742749438548378148802894921820401374335836733965208526507359667860618,38182514128550852534574093521143648665472490742749438548378148802894921820401374335836733965208526507359667860619,171958756401410318279811464363291282430929977716214523539282281735969299272247411191356355358987089782905755186091264897542370446,20991059131031532993141047895909580374869382045436343205478794157222692246933472612656291748895170000662590389628951054103697,312791155741088583963464748465331970680418262943495558205417369282526801634907555722816765650107085926806089778705554,20991059131031532993141047895909580374869382045436343205478794157222692246933472612656291750517802393916313406131205721666709,233962301555014424234258105368425575575,312791155741088583963230974125208769867550645710810273362072756877283481592791185026224336555716395445062767611065496,8791618351081086608973668406207374556428401399612440186079493588952674302063638661717778775651499699349856110184175318890193050765164403691203179681,8791618351081086608973668406207374556428401370494938285359225072606644506445105686280780098822051262630553096239976625231314123215267374468654281896,5124464892984450321182428105066731996995127808129042963756947072378291941146739684706402113335820097091019427364246500535,2562385147830997679826789208035382812620984201779157772426622557862344450640654972917138483588853646843121318738299827385,3712296990905672186214347040720300168707851512325427782068822586759956269532654379814415150039285041680187353967125181781,312791155741088583963230965970599358899423372843167002062959887222421088873148858934419066451339838892189966305179043,4660951431707867741036878168240302601335271560950395778674212806921227020763465618583515172631341774986655149,920766471063804897024051454382349970157693695935688509355901557992674204200040476023293484301626981607201547896390049757242177665242858321458608,1677031148742571843706129690780564124743089,200727545178490135020066913912680297906,233962301564917944548577176365174404532,2562385147831162818449656029827924714191627721796710178852385711664224693988524419544961999106893209938666255558901872053,20991059131031532993141055551954686400913480401785301204297364238084588860548031716461356275706319923381931612924955796289021,38182514128550852534574102473144125593819806725384954297264560324337465441861022338615485503423069772152825820670,38182514128550852534574102473083417190937752691918721112676325358504890228140642978576366365618729013240163055103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 437658283436976971485058114989152311417461587571476006917473085923001326566838557602877700761918455035014225306881927606341340354358011252971909197003204526757267656870964218317327163075028859022847839153245346750095004510703620743091221842068722750615448971032869314859035602875127372059650219988480199004815089280922595248757820237235664069975785422527429359816427083639417791801134036785231420194384684535023282043066374480139802983684008589240532536361005161979465907116000773866104989810032596017746475191154500872406846491434188658812091603077193233068690778013293255429204360391971439370491051049880906554268727969518967007061860659205275440837596100869507209218873067934968935648138222154939226281482572384630316290443302440266364259713536595060172146583181432352287053046369951912665809828496598790358409649526491729268977269539487487574350140656655830460871441850162489966633596872300094616409843471355943313692020475623779754190086701647402187435708292673319284803436686397148792564651186664560222762594347370879813774513935709531310260419514358587714969122694576786796098858212264274418867744900303060012639018996562627026835844779755477483538820184115689460107061429386139866896813734628789728498404802536589609440721372789120866083337924782491972691873341367090906641325033272402532299599132438390932099864110974247878864767675502715497147338301598186336722019852320238234158747131524261185509853858487968575819211387034979967278114293452925941185488914228583990919960224106048764887954291016716162327386149285468000790154574901405786662120688457688117112045370817578923278769974239119203505154978058962723303302514439576402742800032685112877765221411437273557835467570409657034054603453652560706999510665519526654904372550007943859098335330809411140159974621040548966434039371739981779322569133826216463573730586544255126724528344368675257481289070898876970326966450275964010771514222550964655807613180998142617948289139033162578741814434633667690836844460904201753707218889245781806212403549046681752830608106836067939590378668814613430862729500957891199646568012917804179705939688254789681649382159038450197949764047487996209605157595324464187232442343080841656162278491757478724168468261506574696753157461513878190512871878913338355465242815174428854880690802058733630725318993908752871503448512879178731819136081012519143232446951794858124282685089149522206186619072274011136162308387766500222899993203624122240148441720423712461104209455780212149802324989153686248941863646021157330910473562376730833481304661649471226391465884316436887284338228954796749796110488228362197895405576203254563137125981575106515886376196464354815257771967541911184033724047991175139028301531396301427108982943382176478329491786188556916305533375613932623388100081984091084765749735733541635769640727531583897435320953163906667969378313874153919797293524992480391039632307175606209311425186597324911554966467748388731627388900711938329470257810547933311728314304658072019250844353710906761225606895432244592)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [312791155741088583963231047463478061032589668892593510156140547112423109209362409374735693130617443308843965863802409,38182514128550852534574092525707929553153813318762343189023622692486694127403129097845346992145657784819926545966,38182514128550852534574096007759830714405701519660679282482349305175675807139961538156626894077296904160353040021,11539956796951374457636581507596961265042435379416019779046247466657186370952079715341466586445063913892867948269054358059278019636344473,38182514128550852534574102472961904041632049539629905191153270611105636172660288264188318042079472732960427456156,1408686132440383593016480658316802711467904371429051113379945018193841353037455109903536040532342486205991221710607919437343375865503,8791618351081086658883754656295567596945775230880973187475563009123735526209462191809336305146752142735036092746188491303948552374691485690389182112,20991059131031532993141047895909580374869382045436343205478794157222692246933472612656291749138598540868737849208522546460322,127613352363962674435009093485245904550,2562385147830997679826788073231149948104076270331224080899767396248679196571035070523088725108768710096186068969701095080,536890516940003330119836495456982446023764600048194288187573966568351351088842088367423525741694238934650791733081770,249804955202339206138568051679926643605776549268196880737225733981363097345634593360735350591658116140273879142094754203996108459,2417939932029751988803423912310816774519306104448444739579792867367092680178000053894048772942617057373203917625993357582593433908908,1708136490334823363818582948912184620243830710078633991928188803997607980397350700416435626611654208189822325037760095966884234639021,1708136490334823363818582948912184620243830710078633991928188803997603041071488083567346514927838703968482925511688334636176359143086,1708136490334823363818582948912184620243830710078633991928188803997607980397350700416435626611654208514449822256085048387104741111472,1708136490334823363818582948912184620243830710078633991928188803997606334892793379210393471642471650839416382341478404986287715104433,199481797840020813060228433077838348988147543357319034088831794064223549479664932574886671728814640894056945876845174487104591391091144636082,63019113360341871358176019917953469806390652010685558697808737795625839851843708972487176151965532037810734883527847207785619377462328806100004172314293,1121972920595890333812318463332629375435085685150885570394189106865074718891167018053780900907111252512014402842329619873445680495019001563428534,8055336103154947038372873920324960467483974738237024035674558703352178328610305447496026272068757802365073081,94535326080625659556958875710234306683231185044115218882744265135134967479299757738893454869722520051122496876867506297877163345593107592890,94535326080625659556958875710234306683227630661563054179574499706749258867883303466566478913314434140680932872995014371658166787048468494011,131005322204248407616818970534315326160615703457779291064731681182275329560989717568722051019243891527501584741237391812953249376492893353660,38182514128550852534574092525707929553152929841310060662557551454402292494105954008622620337585452019512059737789,4660951431707867741039365512923186119194450066989344941694305078577778403902988407897634622205511393817507518,308697109349924874073584979983961900225373047466069019567075974090030983489797379253474952956588857203290649397551969545465476800,308697109349924874073584979985055659127696012658297961668144644902398587736986201548106279658052012506664610963458861759526450881,308697109349924874073584979985055659127695018011825142094860334137902294095306000635804684962617131578710824644464836692775384770,312791155741088583963598259879282178513127234703246603543177794934245323719886997274745136232653929065081091425154755,4660951431707867741036878714615928539821572757049057072788905300098150504177705970655755411698171988951545541,38182514128550852534586334139539917562570861121501488601356235257515556124540195831026912930751930485515304941255,312791155741088583963230965970599601747876192234974084265466853515138144393466941775576468319442318589794096332781257,308697109349924873321996291611593568162026912332455676172724215906464608239298287031109971060553062218225726422131395385912047307,312791155741088583963231088212154637991718674833002871760755137947750851916796486585479401913331808012195472034870989,38182514128553039885472176108073804538145669375820898688040769249836368193807149118937517367255782877380628035278,38182514128550852534594483776204173973742563805462901954110015988282150039950824394724809926885904735804781082319,38182514128552493072790982842255269087460587048586899791081361141501192661377548073359674229311528891967214827216,312791155741102023252303711065935552473469466785317151695176894854702960545428074165531772769163389617694182171850449,38182514128552493206302398284432811022173549445990100250462583302347041982005487488192371630516622376373074376403,38182514128552493139552803411904370947329121128191596669128066978701642921160437243748005199871605188155509159636,38182514128551946260109784601868784675503894431273289364972382780287854453622426702281441128076808085141465446102,20807167169094187686096279875276208558018351120303367269685308288145018373151188113738409035083904004926465508309542139848388591988356823,37682752606192001229685666502081989633641933026869355247224237162470828053324267547778068560395201249575672872819226004535001,2562385147831144470460728109255837795503302222540889670919450127265315998751618892334562576796151367704205524953915832026,341189332327903175013041971441847520555804569087287212898965437844960685566003645300304542665786963210221233426315210638730835676,2562385147831162818449656029827930682070464639236415949079550138487066618127781183148863926944610448960626722096772396765,38182514128550852534574104462254849680778618188125427066442851139565393933934368259544616623371339074704108533470,38182514128551399447428588848766274744183006958999484703438189545513597583530065493953403008487320689021884151519,37682752606192001229685666502081989634636579499688928531535001658764469733525179849372763995276129203361991866844292755601121,4599945386498047025108113586675856301851372695692638412643866796201824164648804739254192558960061204174691693672949462755,371650791369757830152096084503656377329842382296309863786840306256837469994383906360305164579716608037511107488885866846593595108,341189497622158576710943570598282231910114871539209859972910541789222898896583044946568463324993644922818670326611242575594632933,2562385147831162818449655762813251920206609992448702180084771906935548973659952665677269182788448317025469200376791152361,371650791369757827897385081262269235763587440310953312757644055062897054099921504340807800371592715333968362942489604621078738666,3111244093912904197321054299588524970914753045143238427016162069389507221323298546796481661515887368406805092210970291845825327904492,4599945386498047025108113586679930373804041667865175290540712218948607204102629068245649503040197755503932126533511132910,38178544582784687788987536550496460529924267979115805609096970859861423312133688556584743815587820593117351806509714988185328,3044563282901056132292393194288189528413161174447306460155183867937473195389778252378977181890982853118945866034027355653994098833137,20991059131031532993145538048675112038500019403496554892533055719348542497591782843797539435415041268144818636267817908942578,689573290951031937614330630341361036529193507375568856442845161004392323395365189695482986957289641582662409110271731,2562385147830997679827883000406216816242794029750019324439445102539877038934590782827829172550463445318168912257301460724,201349228232417301063863069189273519748654203903727858241455488136355918586705519089068459778371307832523043138087317257890957105291134613238,24941062413525451785301021975615768584462748212866082808028291480619974640856690072476283289562325136244334466150610433653286259877066487,1408686132440504643367843119227648903744187456882162761508581907080278327130715064527619705961182327044241761798811582114917272106744,11539956796952613977944194925976499919244777530992630202772348566046093295364715179738712123441458767777409105274149532443062104481707770,6344158341141041888887863586559640153439421474687613159890460700155048397345411110041715459271903532333914910775802438181756728384318546625997944572,20991059131032885918834236091992751184756208248405780138653020380156041239768322606622144358573911531480456277842249329522431,37682752606192001229685666502048614824766445123114094870297437181615261127226488269064423252204469484777203034985559194973953,41649108596454904383653384598571594673905474547700473015919209364020172435050907052889031049206915137769382230207866465269506,37682752606192001229685666502081989622202709343151517084442856460072353065490977461051335961989873095781255257339116172457732,11539956796951374457641512621214565607773009782241179799993158264529021303416447495043371917865921511266576441951964814570981987574724357,4599945386498047025108113586679930373804041667865175263580765551797967409435613981226018829403053332963359645429900883719,2562385147830997679826788073231149948104120738112325296294498355094064282491777903584014782104190498040976931252296857352,276204886371946574186311750391166004956120176500396127121984859364147850104873860676122743621501539823131828974678843977503979273,16876708003264511321536723452802827,11538757075359159855779043426265338353897432346779164869160656430947384013815668139429165734173516837798971265548613242239213754184354762241626715918,11539956796951374457647669184425884876914094199815764693626909576389773730963237788273176766798882187207129923168771567514305160364013328,2562255494476982855125430131479981190332350403860595171093394553292699768173311636953181875157661515514321890266954750284911547103063,2040889346100215314479974514575536293857556252740261983156864101713478180348630282058973583357299047122719719823157265951612999939950,38182514128550852534574097002406303533978986019151384867034088400725222495836390694407829761222318773325137033089,28571549141139151240456474804858934484697389438220499370193556654917578087761804200643371192290500064952840130561631086771775001461701182688560699238643151008806786,15578148459308954308956952320292739,2582562669242649678239882403050474357744265562924831795576319203446079844213748962343585208045314662560217990871860230020,38178544582784687587152938562330936602504129377563883550351413623359453656954951853133723805501322406729567887569319828240261,41731720415032273898266147763782712241151809480168782351427750707786364257506691760354450430920992734631193439317290756716426,30493768945598047624336920371084795362033270174340439543118375730146862468949535322355389476520845368239037541657308903356306,30411136949499266549467930957881125124403219931495888017263758811765922460077480470707387864686094699330227779637613749712824,30411136949499266549467930957881125124403219931495888017263758811765922460077480470740056301463187502332202820330504608397290,2040856853629321153125007259619428779805903044451400408917377163423297439054403097345283296273192311654099923592739779984114401261567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7400701397881048844603902523004264181851672267811789822225882073565308918567464902871727524470613982466534875291417508154633493818070908859621067845644974186657677633746538778405891673962944602006805001751492136205227828152785355513927502328122958194415326430680250565203698848452788503474533948784130553847515825879758996871755750308812692963040532103698470303124014837518195351825672138385006722371386635227119363606399628541635765963453728297666077421617989072504235001125861584129978521296425926466705282816551520619004791763040462425842621079060821202887055300506331483566810014664550846078933092403958780875410044151749903220210449934332470416638071167706909986220113718802202880705976435515671139011313838624772147223472252497810352780985410588183634210975898295959756464298884859658163938148026773340590824427237805632841628451372200692159363834001105615151651508634650953196265535332008823518781092621586267423984613183036410308368268687950209283576112215316488578133205319206491442626629878258936661748278010316609250776797708734690225157010999759103477621551250022701092704244327284534426344875314946903912453816645072898490281159572985977557901876750840099999878825903255898194033481566245936406769182132808069663654882302273840974320937723922023711854110104000384690862407296288078758800596440429531861168872297349090184179491239895092155326392401935016501196687131281485870079343941238149655345590876816683722104731361788444124010084883223154710151670314326843959490437052713015020005451287560387583497073070371388120224545440068299854677656078524288447568379946941758448424132331141119195151316029691820132043966466164584758543539286545134007970982246258430829946585873085368158738199390498869239882657625153380694579336876905066852717565097394582667534624338180084356941023354753491094462610812403555657547150527642485809376195225551113650202789363925214163150691018362924928772251799903016715729803004703585367949959890873526547652399230128638926407333031136049076569635620073950769578180008794062527114176077775704175839302078219331760145469723023924958140255821321843835865770508390845885012994661876297545182847681221676050672795891441072195624551972695473125572908799520280329321251310913277476143728723277369222526378154807418037899718673631684645825303869276931286499775741666794720846133395573373161958394964203472779887859163210065703104790663105310733535154301986975449888217124887748671698394770146139506163799400185011265414790075492929419390348597044626624972361637528182610411980572517589584064827015273458431550696840374137663938710350660971498703405012722441882847462620361154067443387846769466616062303285171589062748322136652179529757904944023953023002757614216609593472976016205485566405105737940612625974436108406334942613846554513993168052142662738840070550241185897645714235707846329657202550690022156536937530126897714097536524087540643332893732978392220692737635296177166903502734115184941147422845775760643087912213946837074548562800110841769610701368304098101070211954761639539277284021474004317046089500757312432274319904662581689302682480872299289149227477359971268050137135977421768388980202496312407938912042712315836836666414825419821257766552541713616562751849158411312943266637018170206203346333002844102907574)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [621851092800978927288445051964859846847529530917223364211057086945142287195083058990770160132316736585419884683442427,312791155741088583963231043388908663614058404010394462273315881114638466472637080030299942419608326149587424289863935,55467842586218553377579010650852472289228481744187635139813828411525215717160527985753154580549195372149233268992,38182514128550852534574097002406303533978985830425175576124029506087977401835396419084572217325005595091954415873,38182514128550852534574097002406303533978985830425175576124029506087977401835396419084572217325149730073118619906,45547598716581881822973844610014312685593598657598892005946231347773164795076421920562490011371932370542339930371,46449439068367033782483405159181418104105860756379686836297831080841533060720431562852550426751683552506602961156,53062934981458148152220182519740191173195782814105515592209562456676233675443168939646326806203192220244531853573,69596674764185934076562125921137123845920587958420087481988890896262985212250012381630767754831963889589354084614,75909557226681997793129049765306861775506422649885651294450089027741563071758079877661190662490222163339195300103,312791155741088583963297874465220245433576699176539797152023657689697858509147955843236643001536330367949538492266760,38182514128550852534574097002406303533978985830425175576124029506087977401839384265370850517001890203366221527305,312791155741088583963231002644210551033058385504237636100578093364466943947533285567967243495076390153689708472940810,25783745167967526356804523801351301703255886711877298776182202783097951931776191322634769303851855475696721821294659062839564,37765384602290782212807989854372341856129237798807603660361428900684277523860981987009274249125327268905662423028998944700685,136959585033678019264199031168533859306040733050645211229759412459115566270894411383518176380262604066402691166311666720644995886329935018255,774433391252485403090607109818239440349029867881391873087441019987030177271305306562872154935632660748778236401169710137817070684648575003113746,38182514128550852534574103964931613272801448552558808442662903538727735431804779501339827221103856824105639721236,341189497622158576711145409676033588487128232414827871601018568221770748350628038332335455137178619861082262737458564414474139926,208410738986833360272269975783246212610357539937841711258684751149154756311965399134772683394049241096418895245079629869969322934684249864472,6344158341141041899978542363042899592354378513368021574727835761327811742981477881332451927577578550240873406414775652709238364567266082250398218528,169708030595540884564370199908686294828050858977296492095946188467518565467433730620633685867307161606750847238762689172959587257377135638819,22897948662031411636874574133622498146861533040751121595848437058077567043807926749281622566125985163790231924055282935095930271274481977,1621960557630778655935556959594772199029074213688372483697666475100582708982650418199876669087357772691771426672611338773403515973626006255810878,2562385147830997679826788073231149948104172612968303613950048114895348174674406954664656101017169224027850100015299148098,20991059131031532993141053091397745412333858142839799345027358233354954066732551830301521013917583748807780910592639239305549,1536637459941631156342288680201525755815364805171402563208104619781040587353640515404000501082006362332431134213812783920060485379266415482222937,2528846719794584573336058930586885860708366320715235632694958491901152483907517882443308251696635939226953522355366906364077912734047,2528846719794584573336810519275258229040429666850369246038352843659336050282768381535530616678531975021938587278342326938237466163552,312791155741088583963230965970599358899435133418982374749761732775311056478809442708087704880953359941702830117730658,2562385147830997679826788707405266659246715525839273271445966628520828076069820213587131830202853217548917508449910241767,2562385147831107774482872001031773686099317011043517073335184533204003617601858880315588619979880484229578189588662434296,3487737932268337432128683126414629681148092035921968927353830949167177322442589737812545367415712923474693136481515871692098157862709409118893181806185914939903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 91522860404179790260602813308013416018035725167520036659184996629569927010999560524068520542867707078114443035979877671387378029897740562304381385126566552476006643080885220086624765825271762127825821147636437683151366821122051250905263034698303829749253722428421043808785398861126506613008378746773591953365280709342373269651017495782540522144729132865076314495718598750620661469391184646446808587851085594101578730203883563443820458873017417628450711475347064887539101274180350061374392064374700859920481167726123666732612782738247641132415141089028935108767383059136673398818497684332008749798286848940011819993649536676516158603163572776117036303342659399842506174271967973196702297005660375726715948469246208743902643030091807299190148607048331590209551595010457030274524945689253574372269293538532703654358308183419090355299886046057671708269056377815055588308561398372562605323640985796992571204299125885411914893221822323240871783702105293358125756926341838765584671088813148860862614971835450195547150241798109433744973476004043621394571855602813518722931005871500735010053505054302265403892328133209373937682041890048625402331924538198381324711983819752100264625881416523361919139008366366640446029710580747952137869939134104571970487775761810106419679308989061133754561776052170743293163331190583117490858598990177716827357386166613833613756322347652801282897748506009566229140571942523869968514244970488082366597830391414164430763161053722023490802096652814956721318646249542766237791694677531213988783103219662480260445667902011660676749009553578173413857044483233976039320599593085196121829758823881588193659269516435624794037510315655050673472819088301409338492922875414457241967903462398812321800624422626508141166855921187812776015094283091381576974800851730698160947675999621790329042368528035765037744759655243823943127579073153523318489245715072035591569544560405774195269215234073458994477239078310495126664029825133270386292022232168361951910895126363231906608308967140704592761061850254820264066305174443278117878707015368332639928352407229701968914419387603959857916849979161088536317237049039788509681464290743790523411908057781445834540063273167963244662315993141670684643034313063107284043026387755624101249214447699428323116517941716695683969960019382567533148573330023606535840303364141662638456082384898441737013575832029794642828530450839825961343041156628978682596593395038742647636699943138090874620343904433367320876965615878216751880329102029001351926682924408570688613988274376183600567914263454856419361441094148868619981817840537404094162319978709560760799506132178242538256865545100867294021055128691596953136046854771609921192320039462832549351027748451710569427966763932556788480580474117639308023473642730984624241687262315859890280196577041652128373131427503227412669711437458063409714078983101468971126275324464781165902847587862182086534219895691789465858242975871843326385059849787233139529122428442177977019686247346)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4660951431707867741036877682573079544903003831084919072794486146319517257728585305630412737905270473684532158,2562385147831107774482872001035852732073596373827868712643506445754853184415809570519317243356471218902972939625174252541,17039152381457183721900534427614425291595168767]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 120060336642502734930947934255864141562118088319675657441276136856897032237369029639484064553406039746315462745191758604017650551287500689384789981601267706279358226486235374977776306553870627711029645278692740868298375341582344479964566775062070940983167215088992169457297429373793573697048463607369503405543397494491006035503276843471860510406323015376802794724500593305680832308412933535078536956568869029329026297611048116059462677220966891921602053628538988597797400807900197254027659658801699421753450354932794194079803219135431594168593116760253301818427321858175107493025213017477401021038403112612643817869221108100779607101753165349177018040464421962702778633600432029405519413709281914226063254192236116620361446135420315020076904002584032002288197954701192309138412849585637503911911426728893736398693777851942765738050070019337350831115223966190489754118425092362613934664107668147333872160588320197764483904528721741875542078605269595774948134704607737525762693653105182973489214279157052846393416363718310321986000522479826659281463040410094337470317078206734886358760601468634274609761095873409732786781597151678379023459512713906474764383700752296433257623479153196462248361475800095427476592501188463938263504581488539454736756641825989102831127433455421665943382708303780854551351056946598432395041910415065563985138383797262348116381052994602911368084296361387875265912272645486897216028132616731140217631695868026856504275978794762483788683476697688558036595982009857507227869331646079990470597337546720649025869964347921396910475029019326932481299884808300610520983807963000509166182149881377746767618835587548143454689846361391118318772064473795609087976380472315433061069649437358575277492096802678255908865756118669532954195931769446932081426555888314423143296934290577686773937733983146032560879590844845843244354315448003489997106451221622721337268734865031171853609597354664256422445902807149351926438458043376553394855890211434051645863602013986423222919357333643399815378405863465712732001005668334514847180252095083337031517901679885279921541513581027216190899191216817036860282058502546791450441588560618259697374183572504041107788159993150549910706417130288465010446873971544189054494139358811293022275703537231468097599261128430581139436497754970837949100824133462281301714981022920113597756421241312700180466481932780321925308482433954766778308257847962542418953988486785840971422940137585782180009138392082203023397551497210929602874384520611479666785319772938549927280277504576546460094283181222316400369922143769665393406691676214805159372784743199173345432225843301693849116289884184593694889489016668371209494370038391800210960632950824289106867304074607130118100009263774313970124203259456375020117)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [568963797815901823857040591921030425327305006873151800506020458164896060903900177314055972272471762123898]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 123 s22 15360 (Replay.Compact.unpack 123 15360 164248773440447219828713497291355158526660236208870874982323904986446682240016627874875785118893154931581096211665670098931827291175565420548557865796202044503941560946188190538366911934344011880360583621146395114903199239405589610173372192066306187144712033159902009190657980575472937060060886566705500077202178931523439261273486831021298183657621894974706443626072208300205942219115676730084113996000360420927267420564182990994383457415502229243218193507259715369335776680060866149946491143868246432840969676871949829054322006831079525509736556434031726918169224696677241365620725085161496263360653119673110268028573516460476978840672007313095301036247797)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037807814762211042804385608586464248849306721085839019299613838671880 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15482
  rw [show get s23 15482 = 33471151037807814762211042804385608586464248849306721085839019299613838671880 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037807814762211042804385608586464248849306721085839019299613838671880)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b106 : f 106 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037807814762211042804385608586464248849306721085839019299613838671880 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037807814762211042804385608586464248849306721085839019299613838671880 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=212 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b63,b65,b76,b77,b80,b86,b106,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j14.mpr trivial)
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
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b39 b48 b49 b56 b60 b61 b62 b63 b65 b76 b77 b80 b86 b106 b112 b113 b124 b125 b127
