import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72019286745091) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342029) (leaf 4374797)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 15944596496389))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 683387635040142859982180859908))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4325653) (.fork (leaf 4374805) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260119) (.fork (leaf 4374807) (leaf 18143619768341))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (leaf 85216110813211) (.fork (leaf 85214231748619) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4309285))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358437) (.fork (leaf 4374821) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 92911484330021))) (.fork (leaf 92911484329993) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732891937394506634678946267144) (leaf 4260137))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 94015425191979) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 742816011366238556284191539212))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 53, 85] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742816011366238554634722770956) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004))) (.fork (leaf 742816011366238556284191588388) (.fork (leaf 742816009595297080363077369868) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))) (.fork (leaf 4374829) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4374837) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023577) (leaf 34638576050203)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 35738356244527) (.fork (leaf 35738356146207) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 787387293610796814962434359326) (leaf 4260159))) (.fork (leaf 4325695) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656305) (.fork (leaf 106107234656289) (leaf 106111529656381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 57729259986953))) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4391243))) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 831958574674898568059919368208))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))) (.fork (leaf 4309329) (.fork (leaf 4391249) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4325715) (leaf 4342099))) (.fork (leaf 4391251) (.fork (leaf 65427317907479) (leaf 65426780905495))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 861672762837928402911524126748))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4227421) (leaf 4391261)))) (.fork (.fork (leaf 52232909938767) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (leaf 69825364353055) (.fork (leaf 866625127531766708720460546078) (leaf 4211039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38, 62, 14, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328745918563))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 67627280851043) (leaf 59930565173291)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 58830516477995) (.fork (leaf 68726792478765) (leaf 901291679798411096616602468428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 61030076637231))) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159669))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138131064978430174593076) (leaf 4227445)))) (.fork (.fork (leaf 4358517) (.fork (leaf 4391285) (leaf 69827109511283))) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558))) (.fork (leaf 4211063) (.fork (leaf 4325751) (leaf 70926621139061)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4391293) (.fork (leaf 69827243729007) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))) (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 70927023841345))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))) (.fork (leaf 107211444477955) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (leaf 4424069) (.fork (leaf 4473221) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 119311307055253) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4456855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 87421711769627) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4571549) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 1025081454921766890906921844766) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 106113677910169) (leaf 106113677910161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517145063557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905424130181) (leaf 1039938548413040041170150916132)) (.fork (leaf 1039938548117874121592288608292) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4506021) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447402025))) (.fork (leaf 128104447385737) (.fork (leaf 92919806631977) (leaf 128105521160329))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716168089641) (.fork (leaf 128105521160233) (leaf 128104447156265))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 1054795642494554958595752017962) (leaf 4555179))) (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4456879) (leaf 4506031))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555183) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (leaf 1074605100974796305447552958514) (.fork (leaf 4473267) (leaf 4571571)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 103915996881045))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 103916399648923) (leaf 138001394393243)))) (.fork (.fork (leaf 105015911276699) (.fork (leaf 138001260109979) (leaf 106115557187765))) (.fork (leaf 139101174472891) (.fork (leaf 106115557138589) (leaf 139101174472885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4522429) (.fork (leaf 4555197) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761)))) (.fork (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 106115557171265))) (.fork (leaf 106115556974657) (.fork (leaf 106115288539201) (leaf 1109271653573455062324326301856))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377247941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 4440517))) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4456903) (leaf 4587975)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 130305886822541) (leaf 130306960629901))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 132507057660109) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 122609573945547) (.fork (leaf 131406606491851) (leaf 131405532684431))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353681))) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 4407767))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456919) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 122610379350171)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 121510733455565) (leaf 139103053766861))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699612367) (leaf 140202699579599))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1183547452574598831010953281630))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407775) (leaf 4522463)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))) (.fork (leaf 133606032564323) (.fork (leaf 133605898084451) (leaf 133605897822307)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241)))) (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4555241) (.fork (leaf 131407546245347) (leaf 138004616012003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 132507057627245))) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 132507192107241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268))) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983342708) (leaf 4424181))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 140204444672243))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983))) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 139105067180221) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4522493) (.fork (leaf 140204578889951) (leaf 140204578824415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959))) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1466419))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 25 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 94019585925161) (leaf 111611772231721))) (.fork (leaf 138000051691561) (.fork (leaf 111611906449451) (leaf 138000185909291)))) (.fork (.fork (leaf 138002333392971) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 20 (by decide)),(uniqueC h sub rfl (by decide) 19 36 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 20 36 (by decide)),(uniqueC h sub rfl (by decide) 20 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 36 60 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩,⟨(jointC h 4 0 16 1 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))))) :=
  ⟨⟨⟨(jointC h 4 0 21 0 (by decide)),⟨(jointC h 4 1 21 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 1 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 10200743955))))) :=
  ⟨⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 47 0 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) :=
  ⟨⟨⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 0 21 0 (by decide))⟩⟩,⟨(jointC h 8 1 21 0 (by decide)),⟨(jointC h 8 0 22 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 16912638076) (leaf 17046683667))) (.fork (leaf 17046855806) (.fork (leaf 10200834072) (leaf 10939990040))))) :=
  ⟨⟨⟨(jointC h 8 0 42 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩⟩,⟨(jointC h 8 1 47 0 (by decide)),⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩⟩,⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936))))) :=
  ⟨⟨⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 21 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨(jointC h 11 0 47 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1597475))))) :=
  ⟨⟨⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 0 21 0 (by decide)),⟨(jointC h 16 1 21 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))))) :=
  ⟨⟨⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 19 0 21 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 139649252048936) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))))) :=
  ⟨⟨⟨(jointC h 19 0 47 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩,⟨(jointC h 19 0 62 0 (by decide)),⟨(jointC h 21 0 22 0 (by decide)),(jointC h 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 26 0 (by decide)),⟨(jointC h 21 0 32 0 (by decide)),(jointC h 21 0 32 1 (by decide))⟩⟩,⟨(jointC h 21 0 38 0 (by decide)),⟨(jointC h 21 0 41 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123156845821996) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 21 0 47 0 (by decide)),(jointC h 21 0 59 0 (by decide))⟩,⟨(jointC h 21 0 61 0 (by decide)),⟨(jointC h 21 0 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 100067638165556) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156))))) :=
  ⟨⟨⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (leaf 139650191573046) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 25 0 62 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨(jointC h 26 0 62 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩,⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2465803))))) :=
  ⟨⟨⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465931) (.fork (leaf 2482187) (leaf 2695179))) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))) (.fork (leaf 3596299) (.fork (leaf 3596427) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 1 21 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨(endpointC h 4 0 26 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3842187))) (.fork (leaf 3858571) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099))) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 2301971))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 41 1 (by decide))⟩⟩,⟨(endpointC h 4 1 42 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 4 1 62 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465811) (.fork (leaf 2482195) (leaf 2695315)))) (.fork (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3285011) (leaf 3285139))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 0 21 0 (by decide)),⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596307))) (.fork (leaf 3596435) (.fork (leaf 3842195) (leaf 3940371)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 19932577816))) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 22080061464))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 0 26 1 (by decide))⟩⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨(endpointC h 11 0 21 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482714648) (.fork (leaf 23019585560) (leaf 25301286936))) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))) (.fork (leaf 31475302424) (.fork (leaf 32280608792) (leaf 33354350616))))) :=
  ⟨⟨⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨(endpointC h 11 0 41 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712))) (.fork (leaf 2301987) (.fork (leaf 2302115) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (.fork (leaf 2465955) (leaf 2482211))) (.fork (leaf 2629667) (.fork (leaf 2695331) (leaf 3088419))))) :=
  ⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 1 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 1 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088547) (.fork (leaf 3137571) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3579939) (leaf 3580067))) (.fork (leaf 3596323) (.fork (leaf 3596451) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 62 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 0 25 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨(endpointC h 16 0 26 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 3842211))) (.fork (leaf 3858595) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 4186275) (leaf 18858967080))))) :=
  ⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩,⟨(endpointC h 16 1 42 1 (by decide)),⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 16 1 62 1 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201144360) (.fork (leaf 22080192552) (leaf 25301418024))) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 29462167592)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 31475433512) (leaf 32280739880))) (.fork (leaf 33354481704) (.fork (leaf 34294005800) (leaf 19932741676))))) :=
  ⟨⟨⟨(endpointC h 19 0 21 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 21 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080225324) (.fork (leaf 23019749420) (leaf 25301450796))) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444)))) (.fork (.fork (leaf 28925329452) (.fork (leaf 29462200364) (leaf 30133289004))) (.fork (leaf 32280772652) (.fork (leaf 33354514476) (leaf 18859016238))))) :=
  ⟨⟨⟨(endpointC h 21 0 35 0 (by decide)),⟨(endpointC h 21 0 42 0 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 22 1 (by decide)),⟨(endpointC h 21 0 26 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩⟩,⟨(endpointC h 21 0 47 1 (by decide)),⟨(endpointC h 21 0 55 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22482894894)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29462216750))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18859065396)))) (.fork (.fork (leaf 22080290868) (.fork (leaf 25301516340) (leaf 25704169524))) (.fork (leaf 26912129076) (.fork (leaf 32280838196) (leaf 33354580020))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859081782) (.fork (leaf 20201259062) (leaf 22080307254))) (.fork (leaf 22482960438) (.fork (leaf 25301532726) (leaf 25569968182)))) (.fork (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 32280854582))) (.fork (leaf 33354596406) (.fork (leaf 2302019) (leaf 2302147))))) :=
  ⟨⟨⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩,⟨(endpointC h 26 0 38 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859))) (.fork (leaf 2465987) (.fork (leaf 2482243) (leaf 2482371)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3137603))))) :=
  ⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩,⟨(endpointC h 32 1 21 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))) (.fork (leaf 3481795) (.fork (leaf 3596355) (leaf 3596483)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3776707) (leaf 3793091))) (.fork (leaf 3842243) (.fork (leaf 3858627) (leaf 3940419))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 26 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩,⟨(endpointC h 32 1 41 1 (by decide)),⟨(endpointC h 32 1 42 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940547) (.fork (leaf 4071619) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 18859278414)))) (.fork (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 25301729358) (.fork (leaf 29462478926) (leaf 32281051214))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18859327572))) (.fork (leaf 19933069396) (.fork (leaf 20201504852) (leaf 20335722580)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23020077140))) (.fork (leaf 25301778516) (.fork (leaf 25570213972) (leaf 25704431700))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 21 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 42 0 (by decide))⟩⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28523003988))) (.fork (leaf 28925657172) (.fork (leaf 29462528084) (leaf 30133616724)))) (.fork (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 34160148564) (.fork (leaf 34294366292) (leaf 18859343958))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (leaf 20201521238)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 27449278550))) (.fork (leaf 28523020374) (.fork (leaf 28925673558) (leaf 29328326742))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 21 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462544470) (.fork (leaf 30133633110) (leaf 32281116758))) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 34294382678)))) (.fork (.fork (leaf 18859425888) (.fork (leaf 19933167712) (leaf 20201603168))) (.fork (leaf 20335820896) (.fork (leaf 21543780448) (leaf 22080651360))))) :=
  ⟨⟨⟨(endpointC h 42 0 26 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 42 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 11 0 (by decide)),⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 21 0 (by decide))⟩⟩,⟨(endpointC h 47 0 22 0 (by decide)),⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301876832) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 28523102304) (.fork (leaf 28925755488) (leaf 29328408672)))) (.fork (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 31475892320))) (.fork (leaf 32281198688) (.fork (leaf 33354940512) (leaf 33891811424))))) :=
  ⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩,⟨(endpointC h 47 0 19 1 (by decide)),⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 26 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 41 1 (by decide))⟩⟩,⟨(endpointC h 47 0 47 1 (by decide)),⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 34294464608) (leaf 18859622520))) (.fork (leaf 19933364344) (.fork (leaf 20201799800) (leaf 20336017528)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176))) (.fork (leaf 23020372088) (.fork (leaf 24094113912) (leaf 25704726648))))) :=
  ⟨⟨⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 47 0 62 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩,⟨(endpointC h 59 0 42 0 (by decide)),⟨(endpointC h 59 0 50 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936))) (.fork (leaf 28925952120) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30939218040) (.fork (leaf 31610306680) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 42 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17651695740) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 25302106236))) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884))))) :=
  ⟨⟨⟨(endpointC h 61 0 2 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨(endpointC h 61 0 21 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 31610339452)))) (.fork (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958))))) :=
  ⟨⟨⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩,⟨(endpointC h 62 0 11 0 (by decide)),⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22483550334))) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358)))) (.fork (.fork (leaf 28523348094) (.fork (leaf 29462872190) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩,⟨(endpointC h 62 0 59 0 (by decide)),⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72019286745091) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342029) (leaf 4374797)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 683387635040142859982180859908))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4325653) (.fork (leaf 4374805) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (.fork (leaf 4374807) (leaf 18143619768341))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (leaf 85216110813211) (.fork (leaf 85214231748619) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4309285)))))) (.fork (.fork (.fork (.fork (leaf 4358437) (.fork (leaf 4374821) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 92911484330021))) (.fork (leaf 92911484329993) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732891937394506634678946267144) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 94015425191979) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 742816011366238556284191539212))))) (.fork (.fork (.fork (leaf 742816011366238554634722770956) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004))) (.fork (leaf 742816011366238556284191588388) (.fork (leaf 742816009595297080363077369868) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))) (.fork (leaf 4374829) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4374837) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 34638576050203)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 35738356244527) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 787387293610796814962434359326) (leaf 4260159))) (.fork (leaf 4325695) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656305) (.fork (leaf 106107234656289) (leaf 106111529656381)))))) (.fork (.fork (.fork (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 57729259986953))) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4391243))) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 831958574674898568059919368208))))) (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))) (.fork (leaf 4309329) (.fork (leaf 4391249) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4325715) (leaf 4342099))) (.fork (leaf 4391251) (.fork (leaf 65427317907479) (leaf 65426780905495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 861672762837928402911524126748))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4227421) (leaf 4391261)))) (.fork (.fork (leaf 52232909938767) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (leaf 69825364353055) (.fork (leaf 866625127531766708720460546078) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 67627280851043) (leaf 59930565173291)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 58830516477995) (.fork (leaf 68726792478765) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 61030076637231))) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159669)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138131064978430174593076) (leaf 4227445)))) (.fork (.fork (leaf 4358517) (.fork (leaf 4391285) (leaf 69827109511283))) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558))) (.fork (leaf 4211063) (.fork (leaf 4325751) (leaf 70926621139061)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4391293) (.fork (leaf 69827243729007) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))) (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 70927023841345))))) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))) (.fork (leaf 107211444477955) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (leaf 4424069) (.fork (leaf 4473221) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 119311307055253) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 87421711769627) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4571549) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 1025081454921766890906921844766) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517145063557))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 1039938548413040041170150916132)) (.fork (leaf 1039938548117874121592288608292) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4506021) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447402025))) (.fork (leaf 128104447385737) (.fork (leaf 92919806631977) (leaf 128105521160329)))))) (.fork (.fork (.fork (.fork (leaf 101716168089641) (.fork (leaf 128105521160233) (leaf 128104447156265))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 1054795642494554958595752017962) (leaf 4555179))) (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4456879) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555183) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (leaf 1074605100974796305447552958514) (.fork (leaf 4473267) (leaf 4571571)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 103916399648923) (leaf 138001394393243)))) (.fork (.fork (leaf 105015911276699) (.fork (leaf 138001260109979) (leaf 106115557187765))) (.fork (leaf 139101174472891) (.fork (leaf 106115557138589) (leaf 139101174472885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4522429) (.fork (leaf 4555197) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761)))) (.fork (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 106115557171265))) (.fork (leaf 106115556974657) (.fork (leaf 106115288539201) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 4440517))) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4456903) (leaf 4587975)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 130305886822541) (leaf 130306960629901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 132507057660109) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 122609573945547) (.fork (leaf 131406606491851) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353741)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353681))) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 4407767))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 122610379350171)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 121510733455565) (leaf 139103053766861)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699612367) (leaf 140202699579599))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1183547452574598831010953281630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4522463)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))) (.fork (leaf 133606032564323) (.fork (leaf 133605898084451) (leaf 133605897822307)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241)))) (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4555241) (.fork (leaf 131407546245347) (leaf 138004616012003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 132507057627245))) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 132507192107241)))))) (.fork (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268))) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983342708) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 140204444672243))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983))) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751)))))) (.fork (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 139105067180221) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4522493) (.fork (leaf 140204578889951) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959))) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1466419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 94019585925161) (leaf 111611772231721))) (.fork (leaf 138000051691561) (.fork (leaf 111611906449451) (leaf 138000185909291)))) (.fork (.fork (leaf 138002333392971) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 16912638076) (leaf 17046683667))) (.fork (leaf 17046855806) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))))) (.fork (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 139649252048936) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 100067638165556) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) (.fork (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (leaf 139650191573046) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2465803)))))) (.fork (.fork (.fork (.fork (leaf 2465931) (.fork (leaf 2482187) (leaf 2695179))) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))) (.fork (leaf 3596299) (.fork (leaf 3596427) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3842187))) (.fork (leaf 3858571) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099))) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 2301971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465811) (.fork (leaf 2482195) (leaf 2695315)))) (.fork (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3285011) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596307))) (.fork (leaf 3596435) (.fork (leaf 3842195) (leaf 3940371)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 19932577816))) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 22080061464)))))) (.fork (.fork (.fork (.fork (leaf 22482714648) (.fork (leaf 23019585560) (leaf 25301286936))) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))) (.fork (leaf 31475302424) (.fork (leaf 32280608792) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712))) (.fork (leaf 2301987) (.fork (leaf 2302115) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (.fork (leaf 2465955) (leaf 2482211))) (.fork (leaf 2629667) (.fork (leaf 2695331) (leaf 3088419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088547) (.fork (leaf 3137571) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3579939) (leaf 3580067))) (.fork (leaf 3596323) (.fork (leaf 3596451) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 3842211))) (.fork (leaf 3858595) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 4186275) (leaf 18858967080)))))) (.fork (.fork (.fork (.fork (leaf 20201144360) (.fork (leaf 22080192552) (leaf 25301418024))) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 29462167592)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 31475433512) (leaf 32280739880))) (.fork (leaf 33354481704) (.fork (leaf 34294005800) (leaf 19932741676))))) (.fork (.fork (.fork (leaf 22080225324) (.fork (leaf 23019749420) (leaf 25301450796))) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444)))) (.fork (.fork (leaf 28925329452) (.fork (leaf 29462200364) (leaf 30133289004))) (.fork (leaf 32280772652) (.fork (leaf 33354514476) (leaf 18859016238))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22482894894)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29462216750))))) (.fork (.fork (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18859065396)))) (.fork (.fork (leaf 22080290868) (.fork (leaf 25301516340) (leaf 25704169524))) (.fork (leaf 26912129076) (.fork (leaf 32280838196) (leaf 33354580020)))))) (.fork (.fork (.fork (.fork (leaf 18859081782) (.fork (leaf 20201259062) (leaf 22080307254))) (.fork (leaf 22482960438) (.fork (leaf 25301532726) (leaf 25569968182)))) (.fork (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 32280854582))) (.fork (leaf 33354596406) (.fork (leaf 2302019) (leaf 2302147))))) (.fork (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859))) (.fork (leaf 2465987) (.fork (leaf 2482243) (leaf 2482371)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3137603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))) (.fork (leaf 3481795) (.fork (leaf 3596355) (leaf 3596483)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3776707) (leaf 3793091))) (.fork (leaf 3842243) (.fork (leaf 3858627) (leaf 3940419))))) (.fork (.fork (.fork (leaf 3940547) (.fork (leaf 4071619) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 18859278414)))) (.fork (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 25301729358) (.fork (leaf 29462478926) (leaf 32281051214)))))) (.fork (.fork (.fork (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18859327572))) (.fork (leaf 19933069396) (.fork (leaf 20201504852) (leaf 20335722580)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23020077140))) (.fork (leaf 25301778516) (.fork (leaf 25570213972) (leaf 25704431700))))) (.fork (.fork (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28523003988))) (.fork (leaf 28925657172) (.fork (leaf 29462528084) (leaf 30133616724)))) (.fork (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 34160148564) (.fork (leaf 34294366292) (leaf 18859343958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 20201521238)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 27449278550))) (.fork (leaf 28523020374) (.fork (leaf 28925673558) (leaf 29328326742))))) (.fork (.fork (.fork (leaf 29462544470) (.fork (leaf 30133633110) (leaf 32281116758))) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 34294382678)))) (.fork (.fork (leaf 18859425888) (.fork (leaf 19933167712) (leaf 20201603168))) (.fork (leaf 20335820896) (.fork (leaf 21543780448) (leaf 22080651360)))))) (.fork (.fork (.fork (.fork (leaf 25301876832) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 28523102304) (.fork (leaf 28925755488) (leaf 29328408672)))) (.fork (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 31475892320))) (.fork (leaf 32281198688) (.fork (leaf 33354940512) (leaf 33891811424))))) (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 34294464608) (leaf 18859622520))) (.fork (leaf 19933364344) (.fork (leaf 20201799800) (leaf 20336017528)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176))) (.fork (leaf 23020372088) (.fork (leaf 24094113912) (leaf 25704726648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936))) (.fork (leaf 28925952120) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30939218040) (.fork (leaf 31610306680) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240))))) (.fork (.fork (.fork (leaf 17651695740) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 25302106236))) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884)))))) (.fork (.fork (.fork (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 31610339452)))) (.fork (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958))))) (.fork (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22483550334))) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358)))) (.fork (.fork (leaf 28523348094) (.fork (leaf 29462872190) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4021087984585618641893055467520,2795589178279578608743152335584827031729545696354209435652,285803329829589708179498105145958797318,33103031866896808222679354279858282,40648345780556591932503439260586105,42512821916204311943080085215842435,32453915510862602248068972507730052,319035490701483669138864181300555681927,249914985269416724659593102111327424716,24016036961624486269438030772441308,334986226650931676194744017943636218197,186104251976621770942652866670885540186,334986226591490000208748862462601466203,334986226591490001536914435769689182556,24340595129364760496257937382445405,10397347780615468719630871670534841109873695134828451991902,43242988661935772078342186262139241,41657524977320113908159717963498964063937754141037,265862476172014914599720371986606068078,43162096766047774152942870219264367,145238757746,329669314667782341296265542130132849011,1393966071032167256493725532365818793759093,334986226591506927531424742891830645114,138792112507,139865002364,281815159094115033863545688605492253054,10170196166641362298257338145520376766294757760,461387378545777733428486544686427401446378964303068763896757302540834502021513,1311150395616590034313596228146028124996498239490036108,79660492936459243168279190776369438369388167270804,45110475893359959425771834543509909,138793423254,140940972439,484807885930895959371387288,2733473164185317259833700913570,138790932899,139867361700,3347527697054273456135469601189,17886460906318345687188853634374398122149548454,265862476033365630199739766799394673068,144158921133,45515906152365159449172146427662767,43650142401897039155247632450916784,146314006961,43812540278438790198256112732475826,43567507215594198805125342282715572,1633483645677465335101701452041166331974069,143085310390,319035490701483669729178021450933604791,763346335146651764793902774622221625627686454771683769,28485105885198946079163,265862476152228425857607645678338052541,763347066254478399935320489579232241472735602020782526,18418250380649432011517205115310529,148458934722,145240330691,272040927112345986680885700,147384406469,109266309574,47868193214105512084294097338449657604978757439953,200727544564406592507241439458740343251,4318229862674610502618921439700,249914984625695158819220811248368882134,265862476172035466486209758873743004120,18824324424095979590810715439763931,42837716812101885105776616469959132,763346332961004508107419925497365200614879691760570846,35212749148124799782704444284146146,763346334567017546442542152883858875442943944816431589,5060933436117250518262030111207,51227305351356479409826245152150093067293464952333329739387373,265859879558094800544794316312158933487,319035490404370804974719485047160705522,24016036927774563320228413881651703,42350800381901707335984980167823864,329669314647975301553125222643238703610,218009618108024100503117207157501858299,42918232394773811676058716882440701,1897364678613983802102360643172884673021048781512118793954412781076576028356973054,231611899231391096258998000802481516018629928500109978203322577500130655277567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6848271773516903258444775833868840713673065054643556639297085466036449539587033977208214875544050880167443556801124171373143833625574461182252319951142735663160450836817301013127052457144036897886999214690585815583448354844845393677409066360402171365646061781143753991582957678625645886412700100996373271750254623735172967206880661605071408361494131376934910171140480660373618040644366874055410461658063898145911215379767936767123752008296318491970383112217951847989140136405455477477470729332149400439137977556512477674051555841651812956898682613290098495558799613545237523504616666377182337099971013034121677268006583999184923420268380402593724885080701109344265795025995472050582684533106637665890075221325497627052639240509709870445466222478953454399944775576420195083822910855148099193544257832528085348652693730138706710309712190349513812184596535032217327386094346679427941999201939630787843548525266010668501047142308154746419696649167027323194238869110172017724602030316493843577072274515321175287938722377651587146293611707727515477260011173551204054670109584543661299728192907991904337108229887828915072365546146963466152307219275530329097448864094194686649535658784717288743571534882201361786976173438917550281806359344520043204991369021875270783249681723608140929157898435604523763090424015818542948354379313541336011480255669968537647828912715470946361731513771440411198492169277151039600439704600754251408411326548452679313711411023334669504501423208498911341108251055488146351576187875155024149417649476467590257881333259752953982695633252421476125931966236044272410720960165125054772746503665657485212727645915977106309695411778634111558869505985691676507530662984923757497800834021313147231028771300027118740211047577451186115530410025940672655233273046571182146382627613695323321631396161765094504991380837264181506812288999782071824341084183032032109451326355153749885577726504806748131468611463283193408731204361008210462431453231928262304129152506291807123111762645106234866167948860907923099695963431541986949239985661564330036624970819160464407977539506280238152924333974891785054128934718480029052521658461471978132720552853926131790133648298818600445285577067832865611584343611281660081718531847960525428711025289761551611305743461213492594959437477468182141170299450202587652038938532773365911718779479179815131771790150040055800753316492220457657986597056980367778588280029264968788514108629028590111313711600977245300879614022166839391488323197501338451138725442653675250831713237442062300127958303082073621942914831792823096645364360767869962086839634198462620526969930925398369424320845436040784213015998938324083440178328310610805728231281014435184597579384383324550641810443168206676979093461609925162173411785297083822408791864009316483902314546439427893048518493674443953039150503062755253452959284736355941699479986091433317410140723703290029475778055908393753955467467733484801132445761097733379609461263376135455732637902317648555900591291482351870553446115014253345950407169384100137240524279979157327903409553507322054043489485895099827587060479084907924019336212568606658615081797848040233197804137672596768241322406676418709369330627423887322169328941370602530145967530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24831634143437829762671816727080720434663968532914126462052022587319603893406550135308,265862475864986437616253342092771201564,329669314529129430119150420398557368861,329669314529122175530890737152614208030,138793685542,319035490562834384738865555117765038632,329669314529127011234169195669313032746,265865153450082596620216333023775822379,13551210846385921242094535146163864151798878107470513304135214429669519103642188368709110258668091,539375989041267636876386658743407640892550269686324312549980040918100479084215709292813621579595811798119704406200892,2828296400932825011121674267707298468085435592226812201019427204921289449856711189079784264709779155314703323874834129963987878220349,38483200980067156158362800534854119232249758588757035673910160415235265219552599100066192205322860760119610380863,4697647407376157709849377656562728351923097601250765924926521601476765327906470964428760602264113787830997568,38483200980067156158362800534854119232249758588757035673910160415235265219552599100066192205322860760119610380865,4697656369089957549251744739668353558990636206327252960194108162245849385446812595734266696990197193094402626,573444380992426446214113631452432870339852690365879236896380062703712569423365382720418009787250524230211,315254382391991764938508639497118944094218582443891558399263818261446640972450065257297800545191352899636106788278853,82160985365846323783935298185273523361524534384575722033287761,319035490404372014638426850633068843603,3050424501049698372594479272532,40242836246227191659959081829175895,13484461251513392787198303295469582760169252232830043689529947385127940136441544823490858790359640,30506655569610208934367595385623131,35374939065254145077710875693716060,184168743150449764029975468500158152892448000119392,145237971553,133428187749,146312434278,291121621600902208966333579933303640689,1633483645677554510311172474085611565093495,281815159004974888406578894859763192444,34888270203713845317000629931151998,265862475865004573717246924568182395519,196739374185465904240951760203689398913,196739374185455023465907422772567741058,196739374185465904240987789000708428420,146311647881,196739374185455022727911539234283033227,148457951886,329669314529127012709926804134576001679,281815159004983351034890149853662548629,281815159004980933183250920594776265366,18056808500281590880445766865867642749953155601338471163726707659538899332242848232360432744731288,319035490681676628510171989515533554329,18457306069516761520894833435774433771441162699280343558091777961005565530826718335489738136031899,146312696477,147387617950,3228670945582637651057015198367,24502240267035117713557344344019617,148461097634,319035490701483669729160002654377611939,149534315172,41297521487585983065686653573010087,38944762012252738341072510657761961,24016036887874255726649669692134058,2700651024622608480868969384942470551835308,45516262685145530513867681840501423,329669314667782341296571855074783400624,367552312547652443674330356292773221044,33103031891077095664547994443879094,265862475864986437616289366491743654584,147384472249,44542310883356645489690779599475387,150605435580,2674006099871630507778622296765,265862476152207871757418897952702206654,11419359164860259581951909072629302826118419139,329669314667782341296265610300122206916,147386438341,33103031891077095934748576775836359,42837340469862738669863241236419277,42189293796789139735238428125500112,42838330904105993188804740166652625,43486615319706200879726026239840981,18290432082335440517051264401480510516526030213497975221584356273261601068588259688973698562986715,18423931272080497397200953258116107523688699246145266019706046373750489801449549723350133693420254,43812500659521239347676858829116128,44461537766838092801243170870268641,45110574874154946254809482911421154,44786056320496519528026326890844899,45434994447018386152554990564086502,138791064295,138790015721,138790802154,138791981803,138792375020,138792637165,41944676733798531495709248820712175,41944914447302065171209562179834608,41945152189828673927506035142103793,139863692018,139863954163,139864478452,139864740597,139865527030,139865985783,139866837752,42269195287456958222492404841288441,42269433000960491897992718200410874,42269670743487100654289191162680059,145236660988,145239282429,145239020286,145236923135,145238627072,145238889217,145239806722,18056808500281590976789308902368215753991359406365216324871398597406045786081002128814937084728067,43893531317140859200334999466349316,146311123717,146313745158,146310599431,146312172297,18190307690026647760595455722503239757115824633985761961848397760027788065104138266736867875164938,18190307690026647856938997759003812761154028439012507122993088697894934518942292163191372215161611,44218049870799285927118155486925580,44218148851594272756155803854836493,140938351374,140937827087,140938744592,140937696017,140939268882,140939334419,140939399956,42593713841115384949275560861864725,42594189297145527381072347183256342,142012093207,142012289816,142011962137,142012027674,142013141787,142013207324,142013403933,42918707850803954107855503203832606,143084917535,143086752544,143086883617,143087211298,43242750948432238402841872903017251,144158659364,144158987045,144159052582,144159445799,144159511336,144159576873,144159707946,144159773483,144159970092,43567269502090665129625028923593518,147386569519,147384996656,147384341298,147385324339,147387093812,18323806879771704640745144579138836764278493666633052759970087860516676797965428301113303005598517,44542568424457712653901311507501878,148457886519,148458607416,148458738489,148461032250,148459918139,148460835644,44867086978116139380684467528078141,149531628350,149531693887,18590805259261818401044522292410030778603831731927634356213468061494454263688008369866173266465600,18590805259261818497388064328910603782642035536954379517358158999361600717526162266320677606462273,150606549826,18724304449006875281194211149045627785766500764574925154335158161983342996549298404242608396899139,18724304449006875377537753185546200789804704569601670315479849099850489450387452300697112736895812,41945350216704183943947613135672133,167493600068568106667903728027558974278,42188679704785031652210304428806983,42513198258443458378993460449383240,10385237520852339916978208663147337,10385257331520041161886863639712586,43567883557833345241038717516256075,142237780994484404413247044098303464268,140908552978892447911777152639637132109,136920868932116578407367478263638135630,148883921072444186920596501391635125071,168822341306323534442644873271630107472,115653220870808533282548192456005915473,164834657259547664938235198895631110994,167493113290731577941174981812963775315,41946301012693421259463800241984340,164842932482730034972550205919299048277,43811946032154885476094455557788502,44542112777886345611356556604085079,44461220852975272587126889360790360,44217831937731452542039522345358169,44136722108775326101690585678025562,44461240662433752828473741698601819,44137058832097216925039268753052508,44461577385755643651822424773628765,44786095939414070378605580794205022,45110614493072497105388736814781279,20771099043283620086169228716381024,20771099043283620086169229522375521,20771118853951321331077884498940770,170158547114699101871142249806382699363,170158384855422272657778858228372345700,170159358411083247937959207696434467685,170156843362579415745898321648043168614,170156843362579415745898352436516950887,170161305522405198498319906632558711656,170161630040958856925046689788579418985,170156843362579415745898339242377220970,170156843362579415745898348038470374251,59180650076475635110764,254147717016840938915656513588140386286869141266459826657132239701170819375806186318926701,2297891165050670612877856215918,2248321579669011972827378881391,1768274557446457557574935512243731018808000416488012908532144911675971000164692208032251843440,2753282622960652468668520829809,13551210846385921242094535146163854277967721870123049091455800063029733860875382387744373129024370,13551210846385921175393767843840022502894628551953587138566311893615558212207755360462318427902835,13484461251513392735318923415495264052646094355977966926771997622242119540401947976740581072900980,22718210241905592385379408646771573,14485705174601380311633969398728901709874681666317335205047054796316355498594201791591193792680822,127415899689466555210558537770085662282449240698429064767893074390830974496753419685667562361131307895,127415899689466555210558537769864806399351942657231152580300209576352539009643967315902361585969730424,22392612161006119100650665973748601,30506655569610208934435771281085306,13484461251513392787198303295469589342991342861636420594207085751209291148824600088437079402025851,13484461251513392787198303295469589342991342858642169114725398397539491847797115251916987604603772,14280401111625964032904256090018685,30506655569610208934367595385099134,24503062276146607402515856693957503,34076795542902018856058973218509696,3446574990340905871745498354561,3327718239459457803828832244610,4991683760158820860556136420227,4991683760158820886948710454148,4991683760158820886948711502725,4991683760158784831759117456262,4991683760158820886944415486855,4040897443361007893925282976648,4040897443361007893925283369865,4734189810298395324043813131146,4654951976229946064833425904523,4654951976229964090227051664268,3763492480381300689683561190285,40891873370475058129241213127889806,3684259480983130226464554357647,4318229862674610502622679536528,4318229862674610502622680060817,4318229862084260642467617575826,4040897443361007893924746105747,4040858754192879256252285457300,3704068939758483449699226030997,3466384448821147227396076671894,3783299521305050712456902415255,5051104882929962842485103203224,4575714142308998702820923478937,4575714142308998702819847902106,4258801487528998338447463879579,334986226591490001536914455560898483100,280485769175771770241790212776003834781,2990996125904086208419263091614,2990996125904086208418188563359,285803329859300269122347231743537779616,2911758290802637288883922998177,279156378920697935011847119112842122146,279156378920707607008699846504945423267,4892646137688395506226247963556,22717160450618391376939224295740325,3387146614605051960198850876326,3387117599499919468166973690791,2773092081736095763897082188712,2773092081736095763897082581929,264533085590115235525574396691014423466,2773092081736095763896545317803,3050424501049698372590720652204,2891948832027175977058364953517,2911758290802637286683556647854,2753282622960706511864854680495,3446541139975180761164048896944,3387146614605051960202073674673,198068764460375793728817864608751653810,3684254645279851767947855532979,3605031317730906067128516219828,3307908780684086572791647114165,3307908778618033211142551573430,3307908780684068547398021354423,3307908780684086572792720855992,304412197529351250052039954364388152249,4258743457023603474596907914170,3208861486807248399025861432251,300424026853304950734035560866265568188,3882421773158037992859834127293,280485769175762097949789580204547707838,4952060006904763897976056320959,4971874301531059630702225724352,4971874301383395579727426819009,2654235326722504952678078092226,2911700261182596077374702556099,2911758290802529200292499755972,4833217761362263787724288037829,219339008541363719832000028015075627974,3723878398533908730527935632327,3723878398533908756916214698952,3723878398533908756920509666249,4674761433972263605541853205450,301753417108359442265421104924573504459,3723878398533872701730916668364,5031297842006212819711761978317,4952064843050818288247933375438,4952064842608042356492755145679,4258801487528998338446389351376,2990996123838032846769093022673,2990996125904086208419262305234,283144549279838837827711850011837141971,40891873363221060489675871935042516,24501794601365354023634349066752981,5843285304456239268102306803991940372950520790,40891873363218994166107041290752983,200729086443508504259230918422594786264,3723878398533854687332407186393,30506001937267399695828636403504090,24016036887874255690620872673104859,30506001942105612235952505587766236,573443287033263128351539335683639358147474206201425914317405297005542285191418393427797641194649174086621,2183405872353313682518170015185293853070302,249914984615789220062894583661262017503,38944762012252295511121753501864928,38483200975585479423270175445883201999421932436180194020478304076907790675090728343652378034638730101658044011489,32291636424574613711617968346076130,2177945402285968904206640183897930548646883,1221353543926292782081726249414979082965652575416226788,2384862337841872064372357677836289191908325,346269247844384348061864395164870611942,271180605188872149213038052640083809255,291120890849837898483458291631384105960,2814900154965600216844960388335891620369385,18290432082335440517051264401480518745454985729873592849968069295758432402903533815311676659667947,133427532780,33103031893493618976058963810030574,34888270207340622775844516380742640,16876708003264511321536722106848243,41216391921714895419078755432961012,38483127563471518015089021853698598589475369900337827822873623296702148252245218617007199807971355816310597161973,3836087548218650282393803440915119821295817719,41378651200962255605637966211027960,329669314647975300667699521503689708537,463035414252748766247490556,13630809339458528983141885960885247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 52828240471347486852505084083385532016850648651350047067979978772052116493621758690344327684355882933442157669882265667151962351431897399557259614542109027026625545827494535761382374550771369277702859592202829119644944915242513847124385849693162082201057734656048410723614752148433444452886861069520697434356540989825037828357502477853514791225890755895859879579763867530666537955563574186109747921859885965151694743531080546281673405604808168509957711365587790764375931436894806636719725713738944178568962435510396389626909654837834523751931446657962469534029471630148578879280846399793013761765221808083832344699612344964731089076419073316061713307341420108476217570018136338550477314646387372328669162888375266574137742158458180191501068092495894563404578185143907440995971414479141147746565482368953917035346530747416689221393717040357478039311543755025272958370338237811258403768803489704310057157041580950335316132127371379140720440863967320894386193781576015074247489010018529469679435876093678820483464380579288617974405784562908506128922651400704536714939296684885145447106385774061836711222932132550509476631190907221042479130728639689638146597101241680558569669310374752087424055153383634186829788478770401574581777335477954044861707513085159138422174521079127451125127596470192510685037106525352589815072262344006514884041962198025316431394344861704468409968187265703399262607003585633145627419592232565898244698985948028208728780097490307563072974491759050343062911537280047209714936999806506174495385519560630593117882988747049197198511712112274049094185142694859945954878880678494793634860341567796442272086235098623161721264962514287771330526034388722955182049110029967337223940087743652249411450549544980636416605461424140325925071912781859536967507995951787694898255637228395159419473850551977818032345443914562836647279965125963092790441939648304223510824183458225358089581995207791227996400733335111143669178232136018417239973330356853496257694268792036338605042200243741303771573668640571322082360270152662187012417738580574346450646144041909278276930888891404519657026601734692508471671714004687515745858886343148174724850017262567300378499155389405127728877753343433158237464744109970040258622030296978208277312281581414140975733828177935781350588406781505100532819495914053946036904338959616115343227784848690069708674429898792230406218764207974150636825256681096137774181002392932100896764996229487704938147381719097783543700714769167029293265425109851547870063091592563965990024913244623330550378137313734735081042291134570349495833821357856831495785984957038307559112605764489934854814783020628974595271737855138307112172203661165599595447188350093442882482859598705862299914661334897041917666964710892221816997901304785033297420141702836798310113441504560370577261576727316520242940038703106633049114958677556867772380493528981397700418816313280145643983015056122619304879003917314345699179340999393456786681021179034156632392509420575378790710749245775304239019077876620019861770153694616686000379349888108427012654721096245360692199347317784675146198448585845820589710100204179920688781143974247935443677106257877655034114333304517316762506220377648742933342505939859025057428082803727413005646844337713138022013497723920688081142761913902439585746734047608330911552427222471305855359911695344964212166299522437407952471743669486934578817007175469263784647247144060405916399254757376651677146825119962784684229247566376068620198485950295647839648024272626876689300271538210183308813344173137305881973379348828519745010014892407253948782604571388725158543338210149869234640875810771130372710525658124073001737747401402534371012801087054058406052977305602592311802302844526830714160891952787791152240272410712810169531520815269618024149783255837334950696669283982151935548986680343415287511520278558680012721419112019186550012870319568877306697885765555080812997644773612941371370119892453977135281216472543465093052302756118380810233761725977599377329913903072909271257021266750511664634446952660759305326141580172957433522748165597091846898430089868992373729964973954063343414616656598797543911810527379236112027948499780482718449165874822822124340501882292828930720120838821004495738564496099944107935532207584847225412288559034510898450425837992129124366385786898222142926035226380675273904120060649343714147149725342748894552064829368160682879227827946497668597050182687361714410810683681290077967300870523777825605708695544)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011845625926320801134388352000,170161873954818710859111029122289570818,5620435763430931010193567583939150291674403844,41378651200962255659681161739211782,55639722121949175288842,41472622673340239647756,299840168737720965272867853,291121621571191647875874471949029282831,281815159430835933474880638422035305489,199398154735197429860928588432487322643,40891873363221060489675871934518292,2057533666085947138561836811053133506529414384531026081818882871838859736134831237713998058520,2024941090464595361181541680038583455952590890232371101808704624649189635338617850415063700506,11330123519617449889640459698842352309521945630,40242836246231324307233082829149215,36835133924360283479665662222242848,2548196547170132843283053141561040324662306,33103031866895037335248278162510883,471342678669130975854173126450820858784991299512947127220377484185426857137190,16815698448429446380224534760488753492738020397,15659525655501925509137795014300722,1878274500168512362970213590473108228356885165888423691762902512295674181755657607569859089460,16815698448429446380224534760488786478623724602,35569628373830396744766,21156323123231199712302316513870330060266546622112786368891438597902991699489849900156595759513046715249627510427008569644099,291386395800548196677456965,291121621571191648023484453335724659782,4697647407376858682460766417135201091875649226103693674593696601940826004498538088712365216432944224176641099,35536663516926800193840960689116236,2941483366530176263968804377683,2983742025524968219673307057210330543166549,41979636582081642026946842633688004283870207953770059515334566266336175191879873660095626589821734019808760931922961986425943,40891873363221060489675871935501403,40891873370475058129221416012977244,3138748439698822351143627207897035612669799578315847210077,2582563900555306653190321720471677768252500907218216689235622774231177724059471688708399821568490261491306690797891163230,14118582402802412916029945595117531038654419138243392619136849695116681712834792218255596396942431,1886422644073850307315287373226745741001091039463087436765447074093091706954710954394592679009,34238985495088146722386423364818018,573443287033173487827165830801058378768965241919385947967686897319205451054608339690656588203168758436966,41378651200962698327495735240266855,37484250253795317373366051679605865,33103031893493619390405524838421610,38133366589275865827005862751868014,35537218121318102842192608975623279,4697647407376324587913117910771770887156856561607379154833487112799101542689139193621413157197787612141261942,666178650458769749114835991985961426832795366726492372195123329784741712643947204346352033856404638620838954209580154,2052698894058695823760063298294706249766011,32291804823107943934244923040175228,7224068506856297597,30694478365452695750578505420792423932226797933698,573443287033169411268232721936587517067149727958942278988265045341485830274844141154684304877350886773892,35537218121318102842157424604058757,285803573386876887633586804696268969094,34888101789465364883099033755128968,3724022261739514582722989003913,2504637082432525656116913580300826929665162,1611688953327247546187051095222266043143307,40891873363220617767842298336121997,1959755939221891806420951418009483354798943901635061141788348130269849433746191075817194984591,16714210981492461002205270024590481,24016036887874255834744861137048723,167497332467755364138630339294851765397,41216391921714747845126165756548246,142242000547817781380734565951855662232,291120647708517916223070984794799805593,2177964679743216948405753035524182314063002,1611696933888469919870675388316972138894491,1611718202510116595827754823650566471947420,42594724084819185943080543315039389,7672371099083567741851553449635536957056750754,34076706411218009645000869032334499,3836087548219055970208420950206956899867399332,34238985495089327422093531833013413,40891873363220617479581127268865191,149091008780065036875210723805539438836380535887016,26566338151190611399850,264537061606031335744268153004509729965,24989077518643758166356126262236334,199398154259819992294605306656153015471,1520705618576899636024408867811401691915327575013594289,30507170559920549075967700734055603,304680595463693408355882165,1910867075789864140350508721487658278933708660187078671773080759485344282551870994868793447607,41216391921714895509150751201825976,2073829953896623027251984376560408531817826131680353571823971995433694786532937931363465237690,37191879002803437999304,10973295250920563293667903035651091672306750668,13551210846385921175393767843840022502894554983187793873110879019676316734690472458245335433286861,24086198773169456514959445136478316150351828177,30587577290922746492262432213406930,295172401563759381170852164341757165500828585457919291281913727292651114145723125058517416334689702127797591557918745495514846420,39025891684520515013292452289844439,34076706411219190308679180481565912,10397706959259821905587907771238521048732123307904255399129,2582558973951661470348159115472893615237354236696853319055603516990004316667610255094061110568480000514984690950688412890,40242836246230734011422724123432156,2773165830933891100104580142302,44420084001860984345826,23772113184956777227649297989833955,42593892126243182842902128254620900,119644637841643720801884393238174110950,35537307324328882912408855878767847,20121873694116767672762243749450985,19311102275136391848334428920026346,573443287033169411268232721949254043890248579033672087426713692750416467251726242641252393232027090621676,12874522038600219264551661669190627762141023559732835751151,18056808502271491176914992054951090746143859914487407654683403554394258952317529398944425890747633,196741565438495168950199081530099504370,44715231907040337171703,55635704398676391728379,35537218124944732582975341588059389,315254081778541169887855469643602555059079078356525298134320367728202284849694850587417037191719559649242118700602625,36601366995458328401156,291120890849841525408581173290171307269,45945972389896078559834458399045061194933541481000419123006721260698391499144414859125660519301027819542750396554985546126598,29202639150945720172240606017433637974609027048965244246823704078503585735692267492616,13317587264332071635131812455303948995678404942359647830406709092183349315667052011996985614341385,65841795537264115829637043303638628038641390342568885809323735463635312388209925450782912790478004369887659234571,16815698448433340652427142258928121605387293964,24340595100350540825506837190481165,21743495796511498496151558281073934,33103031891077095880720776557761807,35374939035030852013396959259399440,1898644859931857243736651330637943692989066161022823171020400276710465587327752426979315094802,4697647407375957461064760071242498390883961206542959682438676049491272811409681825148034143244495011972846867,18423931273075751124507063126388218019145823563002528229856530824231586205685565392518685505819925,4040908327973623587412740674839,34076706411221699210003795077600537,150928844997184697117351696616239165493760447643472072729286924057999121573066727884366377983774758171,26367786158194048610117759833052444,18056808502271612667848499665935218534450532746743685310566256621408436441538682927931621887382814,4697647407376024210659632599682575044563673338112496244768691513914286732679484253873714350783389751085569312,28595555122125179837578274171551288316283274911761450646432512700460178146565639836964,18290432082335440517051264401480518744048890421218322504647118731407480720749668295925777991144742,44461240682989918998534319831029032,4040896234435188279295571399978,40891873368057206742193742165054763,4697647407376024210659632599682569616367643766405283024672764269871571216324026632909527456459866446262637868,338973910638282798364162168546458572077,1911603098942027462291772675377,38483127563471518015089021853698598589475369900337827823045283753020666905747020129236513790354783404928878187827,34076706411218009645000873595737396,40891873363221060201438896298038581,30992789678530975436446945351537974,348278099692785807195385091746758464824,380176407275923842260080016913644009504578146004178236,2485967374648880936816183350592,149556243485381972631297604233208796488,319035490404372015228848794768568751433,1796857725436021511875542372921538752124234,30992789678531418158304720286848331,30992789678531418158289324976575820,30992779767755925229732102632084814,30992779772592809514175487809623375,27098388731365070240011506409739602,319035490404374433523065760010801780051,4549820300882783025811615125787954563738867029,227307967393471033211458754418721002839,374188634800235528824208565794431372605532233559250266,4179574539400897930092743857500,573443287033242751526634662957328689774345667555340244496346765472063246382234993462874604718277355312479,329669314647975300668005766278350902624,421298786894449198527979409346387962321516218537402657446470358381,1393962083348239311982937650170479235569010,199398154903615306151893098024061506931,35374939030194263183035345489991029,295172401563759381170852164341757165500828585457919287663079614361954059371373283255108368168839017640149152959362722430071805311,337644682622688424010962953846663058816,353595011656118440685056017081438377346,2613538739826831527033527029336060072039812,329669314529118549048597859022709200263,170160738040838447601477548916165318024,1393964741804171460692797453271236814312841,2613538739664294948008883855871606810219914,11240909647793338245559957897831933917141210507,319035490701483669138738078311966053772,319035490404374433523083748017005663629,329668097554839023298310763905669404046,329669314647975301553089130066223830416,24989166718027760831789250001376658,15553698692561835352851384005137409946588042077444954195299447557474484191498220176453297751397779,6154882267792998118155890910144099388672193548376363832726,21824526406976074435153575544984983,1393956766030548583303043014242513600648600,40891873363221060489678076327499161,40891873363220765341790489160717722,24989166718027760831789246242755996,281815159004974887520666802760361186720,319035490404374433523065733618496181665,18423931274070397597326636410698982515841199754267457349518051330738702967686076993479622499440035,6154876281482291610777537947851024582776945037676667803045,4697647407650331801173512410135791060748750085950536308232879508987606844462206210824281368971067169225512359,2991036027539935419265994397096,35293789645192550940581364921079209,291120890849837898482719613321364575659,40891873363221060183424497788556717,981873346420790777589646252755808890103416147543201200,36672854840491326993900825301063089,30506011840789780032221487159350706,329669314647975301110421315500776101300,4035080688291776208104519117822302854303066971692712172145611173346871928479958518480773187044813549603368197937326200245,14519079972037583652822554201524895064180630041212010174646610934450494365256816217839406128240056,23853213104340875800282311227020729,658261284736842902800604772413670097035297091681831318755071202750,1393956766192807800891349315481748187649471,573444380992459056693675080460704820361388256910463164759543063307576836914548827215026499800663468021191,1393956766192847414972606447650544959624650,1393966067137498917906702989015757190075867,3849906101593666033313814248754275998957030289293519871998129667767421534694048415420764807166626450842309426289858348355043609859688580623033054972061631122922279161828863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1720859705801215967672853460508101875825971718533609769064043130786026559214547555039011633880379730798668063468757426606356968272214966984208602286626523939297903259045462194044432429108405304486233222571488540745391625603781193797479796897651802086864339366645023396428791542011875203258535347404884936144917204254745921322101354040266585914813893898821509427235175761888320284568204117610923496772617075160178698200906004468715993529560602860376176244681313844800876808557020152794196720768411568227764802063379523742102335129533245754573294732095446820591521402809864986430094818684142527615761489883816728584128199605320327613174402463809589998132836747601526622713992487183556124020299108980311635665412795223150676470566222172396128016210253443628515657577924455195905450784131552107740114294369217859595086695911388733172949711118447874470078791834855162122300195367108111634351877051001627709560407293223222457263243348150111343838265613577401311656642962434946962351115302517375144136862126006238950367918107198874702811330179675864287946503976976813432302309950152045181111303602309103484739627360509945262600505373482892077308963054532546735135739275638450852406313727919717721806167595526187235012711147243861227387568616541777454427694349202449380390882485666104130369737670861796993504311145274740645215144264983350432662967337737348706155216682781566152636223883456095703061651579270894601955191691641690075731733300241474350266795423260191056587463658420426120325017171248348136149568489923427656070660508483499635263503084228289320591274274313147333069370032341380590766162567880505068620262641028799094050168064440916667648724967419166153249788586516231399951672797501418598009690546126212482545645144769092637878212556281984179755765554794060651438075063504854303858446082336497955948297314310779306728051881882367960773815942008110769872177643537754197260050720726656333379860732431036100326151526218626337980224322777896463131044020152494426921017126347425908978948500607272036109734571109296924623259084643632488189760884257896393774201862398592762018994687312692464830208759643730697709921797073834728904864440558894375199715096021487805973550458347853052060217016877619376288325258780010367488585358332301054185991369573485926051517030428786685026713218405156928495000832767250749371874046578358604889903674763586175264856050806047746701234209713822884388829575888463818248741063916073010042503720697156355744534294282488603883823168970987454489354897028985703595027064050405938018269469756637279360637506418268250068772103022303856312845130211140291296797941908490424193285889662808365325516045394455656019570560793799287455031951676737177028039850007961461401302206901819484303683028719508697815037539759368673133804004852793891964973997571113211378404998138980438714487969125828502281911556907724034622300180368914318600916914097909898169008697734715288574041556834456941484199920138084431265413868742045938135350691179993472712402602768646773071464955069128596685279585276522788783248779618650872524389355056607129642005316421504946343171568447352085685764131617909822061506879151541831259393771360401241821040371759605100842875633239098190069631873395491451998751609458710989039853778923134066357297252125729208140008708384174411277672174230703466519041650552922081447845852391395084488009599383973416768932495889785970743451037460529800858965042843385741966116595227604910742526906689543800824838952054906276218793071237579035304113693365308335401726774065452511301348833411005882210003555812430995682724304723207779487605822615511191255789799375969813999734560213783891219687541972644746034872133062786717128133091998383170430726933307912039317244324367708999474)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2991065041759606170366186559188,319035490701512684686700505707836348117,319035490701483669729015869874115712726,2177966009133472012568690941952080027850456,1043087262648003240134443097832643367801014883386273616356755560484196884257862421881681352416,329669314667782341296247527723570304737,291120891374731728843041253734924097250,11330128965464792009358452805232378657444533988,265865153628366514163547994210236143337,32453915510862602247805089448629995,16876708003264511321536723452794606,168829319118902086851254227110924687093,211377918685599287690293638598594395263327346857968244254655659181446327795502699668772600,30659640820115016975430202447551277154590832178254348887762563385807763949596173866746,70000401249166187898946776283261860727310448398012389936396993646671147359487133131345450307193345787,1788644917209794975174401966675147874506618740483300488803240342195451953099518543323264128765,40242836246230733434821234062300926,149835219634793191155165445502680354811083862928025466511074038754794145073467039922754621395263231744,38944762012252738395109109116442370,5422347146567456515,2613538738690739287034784303171655326242565,319035490701483669138720059515410061062,2582561437929882682557515111895633879440530112971572274313724146607185946020696705623323358077331030838100866489107814153,16054320654105737759722588630457771176484901353229476577650903304800720908093978036664663302412044,2582561437929827636349072630110027984785556548833890608986876579936905097394713169044275059553269651348035079236897937165,4282249478101933452294198662470003727112935183,70000401249177130102987980837705197825167299264642927163795370936626446739150280328582240114168239890,40891873363221060687834260908545811,2613538738690739279780786627597314229802772,24989077512599129068274180000225046,40891873363221060201438898713958167,319035490701503013280161600873924925208,8386827331073982442736405815612445638673646835365862512410,319035490404367178935094348918694090526,2221506865165955644604127453975343400064801,2853011780385303424781479387309118018885410,1197407569992621785689112292567490223501408153194993444,329669314529127012709908721558024099621,2943948836627406061170542579514286872836806439,4416004939326467561873454040683637246882060073,41216391921713714539212268707157802,4040893816583549050037758859052,329669314667796849734248540360750405421,319035490642062546810263893361898297134,4549711394572603867728902718383357571207632689,27747505066844585657968791237891890,3050435390384248141810139535155,4697656369089957585906952240043276238403244400029504329217984465128508977056185551678413875866897602525730612,315254382392009687544787752991318920113148932584781458609855170526173833726089986890532916205858664084012535438317366,21156323117074635858742950302958778992652158267187960281460266761202371377869483224685152559813396224975475419518844486227768,291121621571191648023484479724003727161,41378651200962255659681165497800508,4199315081582879372452476131133,291120890879555712981062928029787559744,343611360027678467343618696126251767618,287035792628589587709311877379946683381301713970825256954904237891676934431454397907077207507380406657245133134034196912326055749,329668097525124832036209916869822912326,37971087502988024648448987171002184,4654951976229946071430495672138,4040869635853421361221945825101,319035490701483668991254199913860306766,329669314667782341886543338082275956560,329669314667796849734248540360750405457,4318229862674610502618917279570,10948139623656942672545396783904067486270909028536121063288806594606267912084584577939675694602085,41216391921714895509161746318104422,329669314647975300667699521503689709450,38944762012252443229196128323901323,319035490701483668991164094934085015437,265862476152207871757274776168365725582,265862476152207871757274762973417052061,127330109607136701433415765421120981066094965315211004669740108115451241359455463323834270,573443287033259048311707829793120612338451124438241880927992869228436703179796226741838743505728295770035,110166583441902507664686411776404850518390888609703400482052226881614209217223735463421459156860860621564904305537632444841860780249799825407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 34778260900722225774675274472398838084514615966870690840245280368093058332259174990756170555763434081465304711660722790576345727911257409964884246326579534998179076079822316489671299372569848071191478133519915217846726849852614566448525453146301651000805678711697279229820716334905584968933953009714889422953703131127346753252273182533052901058687520535838409014742650239850429006412455522667332816287818474551324439707465596263679386852271600428806448469879899073773039500683145658978498978626322620051092324515983626604427197174668837205507819648177378469823492678737879303464954567334693236749329226922473813095998803374955656455541663890929333452265120951487497417929218341118668966305351896810183114563021872847902546833803115172180149634908091306811523705196114500094914283144752241683006696413232873368204043514552867780507794852616659373492433170445888066650116249202204556742970310113796582996701383607018510086887433209466484266801163570563769897463491220590895542308835894660123600610285875309202309036478638821670108876687682451691486293762783363697405395562483767139918300833841771539258143983107141067754235205053499068782784979137196769511705556267468130385963315938814150951631464269752261446285810782359727412868203055136806848690006742142471348073686870317094758065410452132667766380971569286988871850916834912991397878437700769311438424743786094613370404239459210042443534211117416879499783480855384022743014866468120955176516261352842325416901362508773675239499686771136028299102661447351571197568236072911348035212434079506733090947915593974357467283470417645505180655489298257165928514095661017223068335882067379353334063557014658947637578762120784935562266214256553121411461468677660738963675997850389206929604610798002816377435047692657960138058646271653576800664282459753409047246711295496234348771559794333849595198787272055604382807786685806091262095630590738000240945764851488639437540701403628402989290942114936132759906415603470258334218427637435109100388418577940351397144969310323849952844512941712830349654503198334988280299917311924435104128257045577851393899845285410964306322519631187738224943659630827333113425985129406930511399476993855890111549918084212205912380342968983666104799166417344793449150867576744757312068508180565943190135915781669946270920769599293687616438243538232717633512542990902777962005177351194241732092863230206937629116963147136966050090392246470437582219503432261476989588911461112897112037444508761088295473884520858471386243596067505468507066295630804571350735302416833640775592239610906084618200239286369875088744313098515303843241837323377207823153392290819079764689538891947800998926244202369408387496374993356065394532701925634266635012640092277743785587954595490940395258663938206923640825887442470814822546756612721655034114181742429942216083094167696665906324009986214948875844264158124734271635682831587960588524527657598308358048188706517996790459144498073072193704696838577589583429059603912482601855908073439041545337446340990695450257872975122907162058859190570999751354071052763087299629805104391053772947194540)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4697647407376324620505693532123548268114582185395991005908472304118103816443712462831127647166300267224963097,319035490404374432932787937660447496218,319035490562834385624363287459046365212,40891873363221060489669274865276958,41216391921715633288841703815026719,163017207601608971497169133078756891786055622562851959151950507544071070189052049738425080432392213693618384702835367964790036722264451586085,329669314647975300667645414528165353510,33103002156336307969303137751406631,315254382391991763023963294933752022490222219780979578538610064354782196180727818046592535889274641069022704488355881,291121621571191647875658270575586646058,35375028196937711494853616812726316,30506011840789780320482652052035630,369545018587740310148280724233217185840,40891873363220617479581129684785203,334986226650931673833344555347921770548,35375028196937711494853616812562486,315253781110046607232453831370850857787072300413787822500310503734858807166945302639844971351952336399135832121907258,2901987845635574478656581802473863678072891,4697647407376024210659632599682569616367643766405283024672764269871587549877638837955773698441023171136788540,1508710343888484468927400605770832959914422920896256062,31023891237407341176227601555080686949586283460576625047997278212633808503072150460479,5458375943586420800,6791441433288087617,25802968589550694298131547680492479887984815080624000084633032361460503236583152621634,231768171378400542448240814147803275566193511148002956820218000339948797780762145259722824,34076795542902018856058975634430027,1663917155695621200561049802828,1339513580434639072724848902932259241924685,359067793765890657222760526,1654200542771718893480684551250002746935370481346166244276230105613424925772920939460830107727,4159752987235241874657971902544,233349987663586414069291089,40891873363218994328236627876091986,34888101789465364883099027312449619,23853123972658047252904718855411796,21905457970150020451226353882208341,23690844888787910067430565584410710,22554891247294107817265478655645783,198068764460375793728817864613315057753,304412197618497440433306697062836148314,26286993318060046896767398479763547,21743495796512383939867094728939612,23853094207694261821410492064831581,23853123972658047144816119916894302,219339008541363719832000028019639031903,26449272401930184010181749831211104,283144549685900095822527267163457525857,2990941723799463673539741554786,18824324433768419273541642602256483,3783298311493228867758369249380,3050424501787514074752730404965,3050435390384248141813898156135,23853213104340875800282303710730344,319035490562834384295999555770501830761,70000401249177627972600016562944257586361597436697499306323888791963161525554026978446965837011818602,266529037142586083472810039644892960875,30506001942105612235917321215678572,2582558973801097808244842019178698221160408071523440298580118439156559899801527323016499456569716280816743468536944498797,5467047890685610293948526237806,5120204632899912386988392814703,5120262671966055852052971722864,5229211059892921691472682489969,5348137943378281918468561475698,5427433809428478125151754262643,5556140887739887628072771786869,5397684562711358952885683886198,5387783460543863049522776578167,5506661971942742462745298212984,5437269626206829298261298419834,5149982897378657353879138539643,33103031893494947573977835125315708,2052697564505547653836002778307406487197821,2052697564505547653836002778340392372902014,2582558974853501806448261786590010226991696284989749841922543646595963348311615941008998643706551570923898035926108051583,20446451717255293473953898838628480,70000401249166685525777078955207321627070952382737542476524279453923056465704869306071949159492688001,2052697564506023028860735139029302324074626,44461240682990362260824044144728195,30506011840789780032221489575270533,40891873363221060183424500204476550,319035490681676629395561635465757988999,24989077518644348462157684579408010,4697656369090024343660910088608789306570060105255982602044666296756355014772703508835914197355452941456840844,20445897001630270464141534842558605,20121338891929652748654646628915342,8544970855611106921258151401765363858314263720460496818386056737717516816450948941157037407672464,40242687686172464830151351525185682,936568737681099577862738404155463601232019,149091008780065037605456717042326952270141921433748,345251025504495240615438753382238582529960399441749536257254297475743341046961815073215852625705463265528009101925387203528824983,30173973597058584707700336970845397427930230468491314007449610283373037878294871742616,27988471093304639502915942325668938657957522774557657046041321322416770557439012182169,28109887899068747569848408694845408589622673201998415766119559598025452075264337713306,28474138316361071770645807802374818384618124484320691926354274424851496628740314306715,30902474431643233109295135185904217017921133033135866327919039937025126985246824929436,26652886229899450766658812264727769409640868072709311125180700290721273861360431339677,27422946905149825990960751887620254,2654235326575021078678824130719,219342984062014344711117714778482645152,5427386663682822499033326065825,70000401249183098528200524216560106492251635625397209383289107069740928733808392459371975373368268962,65803601433731127897626039295072639139,374188634800191970022543216047095963457744176905558180,1023782633187741997404346413038628618002154144237983909,24016007217213620471101816301688999,21156323113378292870241887052009460637154991295651354668691939236181684954152329988739556296396063162522957054321833193183410,265862395022569457150593067184948779187,2582563900555196545095497001293811021995714909568752534742946278902896868593262644876224882029643009422692379613806139572,171940970033600237195997995404779286251600680852689212471694283243039464069288679141477805647454526834177472206429122055383025062726717872309,1305118050017036217944411349276414111543003022178392248,43484089617517743236688503462456181189098715846842,32688935529756085694503147131349040030095157483256160237766705096769509563,40891873363221060687834253123819708,299846662153940434245687485,42752669776500987183203143244279777820166351591616,35374939041075628631368500943395009,319035490404372015081274842191508805826,163009575767267692380336299274298986854242039625065021755985704416469509042067252761851433557056869322790171835973193157788582170423293843655,41378651200961074725771479485225161,319035490404365970009328808287479535819,319035490562834384591183489746873620684,610769579171677899308273460978708707441186043965005721998786089568330469127540129720012482543582076799698952913623245,163017480166127873920766511214620921830024568423298361672105010317612843844842595982303093992521404563947769490144474238550509184652418947283,41378651200961517447611655521016021,200729086473202139650327648650920401111,41378651200962255659648175584549080,329669314529125799651982405620890867929,32453885800301659398955601280637146,40891873363221060687869446086891739,27747594227541633876099684167784668,265862476152207873085710572049356298461,311059067764170170142491843842923960543,319035490642062548138609643643456198882,2613538738366220733375176948666413886740708,348268039597815355338288729511734614245,38483127563471518115229711444948407410005444253307354513977150186550394581715119500425852273039409905971444259046,2177964679743216948405753035524183924676839,70000401249177627972651895942713628723867135094816730319513616507037512831848877034134400795657574635,2582561437929809263721312007385583748156597014727747934611569802532216134748361598286343626334839644593067764831938615532,315254081778541169887855469643602555059079079792142474615941028068268062629396458045375477630518677900351304250366189,319035490681676628510117919927699511535,35535793403164153969873552872858845321495428344231162145367380125657509443857551765684227901903734354154956881903101585922291,59460827296920820355150501428926916112854782253419710556248308,353584951580955029456525739244800514294,170161386770889481291970973780447467775,42185199317174813712763308650823349887249151716975618123296845932198697217,348931598722219786935161185063677270275,329669314667782341887047811617607129348,5003424393175777386466034349955528688715850604120655864549014577463049118503508339305312703750771903687456630272488577285,610769579171677899308473709763326292761410577249959117509530093117301405324722664870745815642874011851263605609273606,573443560773404659050147651569898022300549499215569965538288838871361449056735897906392807246381704747271,40242836246231619887547615263856905,348265037206904216298512341443082000651,296749918037592283256314193903377695285726636734640142763117549457535563569423,366887697935680064393962976275827005712,4549820300882783025817662116213393128603883793,65889364111673704970863354315557149907776909244818721911970068,33103021987556781633753555751704853,265862232476082076342284162620258261270,1269244030291959321704792418636468296963987994231445783,356903639985527626072656766729055213849,3723877189607836876930057804058,319035490701483669729178021463818508571,319035490681676628362598036925857143068,319035490681695972651577497678982945053,291120647708521543885973544220382402846,3114405128404368115794575498863585692045426717101557881120,1897364677730438982864261783203942632657149718380700355138030137818420790838794587,30506011845625926320801136804272476,59460827296920820355150501429657162094005705915736329411467623,4697647407376458164510230068354965781424420320483813976955483304722467647891200004093820654684219725806934499,324955947427186056256520543708341103452982646299367046176807110790464104200923755179003437759391591130488062605134484137942850047]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1305683705733284109177606469107560714364752084920060143817822437707460824160392568047215384104662906946510263355662885614837318411899024677483120447835896801307791812080232714029445605244840291543325141575773558986058417182511817373543603980284474124453881007486143420822324028095533899937795936602216856283388363179932620599912014188341427687920436652927894431015825820462637238715185118810052513675899749249796928804436709587782112252086016547178033582030093386775750267118529243597332236442582940165540568424859019205035087302032520317606018777705186342475870500423398243424862148499856779407932039676000103397191413431707848347074884428992117162243269481354213120796031960123337096484766168350734589113197263948328629943772242206684424406472293956544130284943845550981486537657566358994235424990680864269199991467636854326863745328369732074434461943529826362410642626494609146770373441452327555421885497180977297107966542088085125455850162345863780669693861501586699645695526212040216169435075914016530258984379298269352096431306966129090193327358326879653094817946349631897111890075672409926547787942013898774433209977032839768076457800093274712824648450896671539192529673037395623735550402302917334649599512382968573770675634995156116863998767676013607531650238306484873270517502860881054141573702521363010213019672139254291406884234162866884601893621960707386048758186609733959829430548071189452773732606662220443387575055814337458032500167482147122341830887573740247957852965528714211758822418874634599638855986471683245538650343518707399570186720077367696372661523896536499291655479686559603725745381568466249688127981856939196542311937594639312468043263285915285332335698808425886247502430404356293825554866472359442448916085675560659501331303561785978503864020007667517312311031198349828417390719261777768248638609898618949062439625291052625230905928565204093997893459917471567668012132111282549499481988325567520985104024187357570509074411323579598169892898768835141335292128728107271778193245652115283053586213681307923687348047927214940838213294037151198990433267662687640200295640627374646022320826711437221793995234853127331716964325134088241044722332668499355476997487494529695703182182716154060605933963200247234228326350025752316587270945004535549417674091691982112974645195030570976920460569319181584023085261834166169785550533145108013912024442313734203333596861237614464103680901799708194110402320078022480065379935428797243248492001362399318288501822152874873523731114052161320538437027128375357217465414352429557697455184238657691513804407749771623786196818428987875118408302188376080551224737431120657526137507246957036376723078682963280597935814953165078076889784482662658505784029765883920420921571629736738800983390838502448822295405888681453528499076643454760689222204796849399190633284020667435777248183914568497411868096335001213856747186769049921587712384507172803363865296600151921697497023508457805607065463670006570665372208301022614120967804475653380794759435894223528134212399370282958723751872153311576546588702355467325804945051311411265227735946829629855308254069337127593500107067394468026582401039994572981397145945044061425478725831773722829849658202154987712439985887761455920207070621361130758927805871470889285101701443839224441533279475829022586236141275190338084841966324261379612752034727169956086713340676777603993155773168566408140576529769556348189889241183882758933960813002310241371355563379087454126484544217373242520784355556351699383288561237734536684596560089652980947282389018686567406862816050159596)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [356243407532905944832218536410596055567,380174945595902327840399768158185431803510798655003152,43812263020971992112173861098854929,37971087502987729194193462860814866,33103031893494947555978831926139413,4318240746696497978609989622294,5124467356211137942742534501158172284010128064010158708033294859714622419959939098750050576159289841812002905089745033751,2384860347001734430674677651759696778566168,343897182860236520634605154593709231625134768513200881666038001673449547058166428450106424386072641077464545667569569220181826074,35374939041075481111470105132931611,41863883893664529782358887467424284,281811264772427466086040667257717398045,70000401249177129313741683568189558530258880457053616361144969841136540035121230325851657533344815646,20446788388587765793299765674252832,35374939074924961284736969582942754,173312598975075416954822248881838317524104260730214415950188137727812039399866802350687446956038429472161705302372011664326990374,173312598975075418307913080681142713645013434976826828466525439762928200291073528861545876984239405699084463741894744558066670131,41216391921714895509135358039038516,24307807068381469058846105047862208944503783713333265234500150,30992789678530975148183583850994231,18323806881264281700792822439783149999965008833764234952019421653141009761627046884691505770601017,315254382392005206414631705768655244657871763346991658582549144972750776487250146920023925542806293605072388449049146,5318446713440576482629029829181,28485105849996857186879,140912772552032865212682853712222493248,315254081778550131874494188454861038955027750483803363371422867466225360652219261270566459278263689471179973598059073,329669314529127012709926735964586646082,1633469686268659232601763351555706075912773,93547301075524538819726037902443335693214593358419,17678427398281841240362418708867029640277277336796263065164374,369432291218759471927498133552524223748963759558793938945714218925922600955610466321637401563160405101232663973436000,16226908237829729717828490520271459,16226957768730665740421124818311788,129132829293,8043506453878359890021816369293685173908588879390431091310,1682408410721665365990612341288354165648044817834364756629289160512803318014253684,13782289708773955664460085886636428032787337398261120539094718984762043396232711346807,1393946130908349620932789491050531862813305,8926152039459014417728471069418556535054937307836848675453,736391492843819627171832169631583461090377949434354320,383148002892922650286087305649073687243541895312415377,2436495720375953157065689635482,2696187211640892872305604800912832100675209005459078126136595797088926,339710811823014592576068265,52380518932220189035523168222937927733366271138702944069268584208698244871361284659883987436038894866504491134126627278092925670990986982605650026142397,8043374755043485771824767765264928817484774874970908105409,1393958760278071587540804192416955302025924,170161792894512194073850083318678821574,1393956765705960691704231821956106315832009,1393965406418169356781791440947541104401099,70000534789114558061933450726453061347078485932347368250092290739012021539973656029574649130715388627,319035490701483669729160002667262515924,7945354893303730358650767282969337130929628946589064207062,3026389329664077582825325792632823814793781424492663355148767611445083737701689096095072140478235956750964453158057777879,319035490404372014933664860804813429464,337644682622684794134325004786367896281,93547390278531258405575843020878933604394110163676,2341312180540069816903910126218939224857310,22123733203013410323673223993293469979877251809,11419353720341902069085449999066536296897256164,42588370336645748193105288280026621498739194305930789271116526,1393956764083169807059252648182152337758962,70000401249179617144128849945294155068624240409493039741826492582197901116141417140361292326108863233,41378651200962255659687762567568130,149556243485408573574319913699503774467,24502408643805422017898334552267524,199129957238692059277636178043274022466557583609330748035258489607,43567467596677238376474830987959048,25513108720202808276324815041835659463858299811312963833404169,1393956765705950777303585162382247234837261,22123733203014383968464673176201558218928233230,51427535022886028589979549148797939328341412428052598654507796,1393946130502622188600899099519903645571872,272040926950099851324168993,315253931471815870995063231953423372230311594589534687855946923232815400778381597508118562224628253362254780967885611,2085220922660530454314859633075111522978308997211081477267810098752678009356595060583266612982565427120854570348497566597232592722734,373705849163171545890333106577998777011078211372865205174205918544010683157174855139029853487253043819085435812582099084035955504,272040926950135035696782129,21410109336719900838062891621577682854874454834,21410109336719332900838696994886380242544630579,1897368296233133267790474080399788890769594667245908576594588854911827949982325557,11630811632072789467846190182100918429129919420561847117489401765579872848149924121814247136796891663091809129632925165359735095767866169,28272802080309056942546422196929402317414698809238411255595673964544531258,2613587256729530010263769718034366040841020,2613555355257631172282820026664919312571198,28272802080309056942546422196929418656950486111661929995102717376034773824,289791500624495176968405493585207663425,26286993318060046896767403043167042,2700651025758591793022964042635276134652739,319035490404365970009328803877353429829,12162782652464525098314664879421233575743419268890211261254,41468604950067456088903,30173973597058584707700336970845397427930230484824202356510698686783800659864785787722,29202639150945720172240606017433637974609027065298132595884792481914348517262181538640,1725578113348403410687269217438660366277601604012199059745722085776210,1436887038174307782891082159906713215894955222476266323,96427856828202430009819342711668004930180967361344805863955284,42837697002642224056612071056186197,5709589710994560870799236688023364626264038231,2700667641189549889762025300306338634996569,181237622382752303759157644861475349256246252739419,369432291218759470559732152420999000829319021544514569720308546318979948449913219738167926469844803611991083283749724,319035490691574103013900472982969195374,38483127563471518015101245064203078325566264885232780385653272764294964117946271852860593864472357450232729639791,4697647407650331809324640619305653013240489044184718022829343169468190761955479177619151467144760284669025143,95279608889926751654723884782676509642739421861737573597096491922238155764896018962332666200393481115419172121355073958151379413118247607196,120587176901122513389319556893259373131269912239012,2700703530345436082490150981280981839256505,2700699542661448727742532269859800998222782,457032058875550982649139870041830832786854271816851654412338958103557419962592805010302275919777008733767755703464656488712305210747568754130080813693519315041987435474,2601843856766451881405263102394783663954224208142894236629977163471843,369432291218759470559732152420999000829319021544514569720308546318979948449913219738167985898220244227932053489949680,181237622377307785888392883821694963068413831126002,55790046249456906936725569102040073017454910636358119026276451515273201434407833072539830350677817809235334351385710635343399498178715930721453109485362937021438972,16861689440491095539872399235934064037616093732027728385804006277416639712190852753727247397634605302751162477069987442831677796670505324205649018342989002619114265438079495793556907465727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 213300030135698895353503048541992613728777021996883031771635733354822335501484381713838889054155515141193313656528127800237404074234214576413056151269776399015784133482666526390528913321586915122703689789597780549507856728469703697924161545894238916704512025904769592813533118234857545387757837427241585952039140926767693924375278103553895100346687266393683903677755818383151516768413956065641090049569053441292129952976203105220866993819959387022388125238212780357008112184653662066425817297974438325750141667090874427416401510350278748873180143788587773922467895770378828753918642797113789691055205270906743561572433483524164398051130578765263961602965336639200648491343025452372538760869007665123929853095802347536406446395470389176324779630541411999012409665798395399829202279046834205285833509749508782122752990474766357378331628994458605591763108078734215998976423638783571140580634438841331326383283505263456662352668129800426072727148378515182850244330080840976224777167916755367858908303142248826057579091880953837092997680047519135540037181752430196700659730125279799991376996589464797083392762828401412764104961101490788343210411048545143515796993399738366368319059418419925142882894074841030560072199446426127688441874801574743409223284157080031676696345163692108626794310543945271931954912279427136337167105777247391536133103846873087455381203066247701160632881413565031120258455335174404097307514758459006552429356755369526295020390923674309030353342038828403978387880928713346868080652934912150922079072322743690935366631248982966412839035999140418686959295638569926747358275112292183390167613148361769085987811990377675638775889626161036753452247597098804209495056508007011647440500960207553385384925096134251830220718252505798021327487979621835447159946531158332714876880217598579946174122969466979608184819155663565002827266850572467193891086218273140877133502441031450654826434337992270704009615964952774741731677799895042386465386810199516796341339657876715774231783570723095319618904959929685975897780384149988352977850219212489013739343023935860886095525558487383320798974134382525458860760645970126379533994864078492820451433746372275092373970919243750329431850248951074354662482394192732149603780201296458801742564217998837567949778043368351088809505828484101289404819779401521897486122518650963535222918210597527811171060767025437446906696498179748962199704076505806257759137218707990488714134031070583560933455871385121354204897771258923649727056553851512939413690021531579493019877135129694389570746749708336390047534980829027552180140186694263747245418298183309468028181873401094397795390180773045530384299142764348813433565143498063097566826724759824916937035950587427806918982330215207373606710301330932749772634973948024790422008669519170025046673513994704357831043732955080270789732692631549951385091025140797942729017312882038155241020058918236499327528320932368089968494376258446080966705594719649514582642356216079793421202631494803914059079354678155938980047629318638746971112344679441958858753490672736659280344392344786501321841165511919033038865242587505393807197079645879602760438791789110854765312094819334842817013483971267323801087310968434628439555185132)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [296512690997165359709892593559790542931864367045976023257162542491959133479702242348342106367464529940244434307066736916945378309,315253780981606207982490106627679870213874546911450874081859352047108490402976792257246712781995863924667651133283345,2700680933469507738920311616560957073398881,23487396055612353481931283091781164685429861865068155196958821472614468396133394678140281290342239812784647401078242479692255919821921452,831336472175373240362488763064743176362736681645484552178926043440002224362013236769137238714635746877552331031159425278883836965908775681795007716851293374,484800654356859102218689745,2700731444133347565723481961229247726492887,2700667641189549889761582578490354269953246,11630811632072954630959399575810588659763716004066155777669961828638898171603261922044498976866439477456676543008600864984998159199608051,1663799498651928063778717169920020305976826927999989106124637830871247615826608951180908838894697867031875563782544473978832727153912,181237622322856623464274220783127977517382574218496,2700651024622568837765965175372848112442662,249905005630645305594903428385948310828,751327671079381300143742187551607743700505094623698221,1512192233668198682106222492145825655498356928107656175776953070317153412052986977595004733859205878700226459090869802998052497548888811797323064,442665837342659405557307462948693549225723297525637636143500959107,12776008300748285719172212175508065496342262917172655365508,346273872976620222534336653701642526101,2058289410048301989954281217794152423947167987620331818550589195165683608427247739761230274661063510335525699243848489833833798204474221500246162140199195127251083505943641883729304995,11630811632072954630959399575810588659763716004066155777640317243548805048884467804010797725530696884752829928463487283466862787286900189,181237622399085857371332945487630528501758534557150,104714646679562085091253825343536968018208605579822689691539421424449729773350589768841717208517529079950474347703569298459238519513928896139843707867059206477126572577636694301715231827664383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16459461137264774200566620789834387700925152986053225784704223359100716204804534673254845017574904199247600834629174500334039388752038583718241521736374388497810433433301981838569590759083037495909441694406643675287504509476067077989479647957492282712752609998382234233890187883384634688576156589172174150336705265621229816235395107494246445179991150372519967053799151097413180330246512411291385766931864895344078329966950401614210723247511178127976703037567925252880854651283154200610763704948259856420140510919363246100939307916745532160247785555615059265455391274230034528722277941230241981899859610781579210208438275924772664972270887715319803016787888526742145399754079559283973466263426411005396621372640254101835423453509241972153905638101847005828037151190478226575827721981871651155757999100254159371751640568583030933470077976136233509583791798185709628412298597495618890423646079455406601404449359345724790995269075246878443874554100856221719381396810676798060812587979533349909096602644120951053329561006127580005510047703928306036649926178570632570013645331513854356228151545359769223575777811826840562397460825824312568986755566874083234747755961969601608601289192296474490599454160726341059581231781817620760944921774643178460042694592398221010421200084661958397950645367439154141863761404663518766464019284880767922948059346062024889963369915629569000843388199617047671775743761023006885960523814110775102280599788883209959271578292261728425188532051371175598334515589448936223614503482991582007928212214438758839527106166075852128605682935958564541694637043576012802055302700556586977226738637221410687197759326313052104821790663450404577643436718133282254027927481251173261109148044933735454789384433353761408846780630480586615168057630931211056273492004500990619059337336596470073636733755750884300301391807601623505216586782486979733914907529017562777391821055423252524733014543924857334381251699038470085129845727940650425275117785046430673012398981866844769287606665677580392123525264379089699976856965765067455014902412114922214061289101227567464566303750318639906506004959089243195228049715539217127985221858976838540688072940684083636792428073404013235627091813351808024208794138924150720773856467703694942110584935364680686333428215343578450692664609309929400997840791561972382232423775016125747360504364707735858262758184356878974986020163017145160892608865618505478313711489443423370686001490210773664368915288830242202111698528698886995259590166158706308858605646029528304607956978118073403524250317308787489385755705984289634532614707885332817066311819204053739843473947368896591538962189468728912614685090699020388794949885241450281041104815361831599067379039747257808887639011964075065382758080504231544005675988925698332686628286061980706178254261125722007478894645355565001447007701546357652159344434188)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1547501512941655631819786535140562089823844020479401515,199398154735197429860928601628237471305,12387878778209883603814174655658603769842539955057919391964799552038120751538069320458278779774614558312255152876395300944756910712893149725121945164,7098830999928351632031398554538145288506580927473103051286085781949261471378360197836638688682015556006748146032579221773016240374958729343719096554281137970832,1419776810555780594599536081031565998506312988777606906450234038519141241318904761231786831729821397064554434626152631721036192259766,3390072630955189865107300346912896542901903051,27098517496472559311170319352798980,2700682262697503523836184520368017353744138,315253780999958676399961804306654564171860605932860295100658517735543870156264691091433425093363293145704451481542412,181237622399085857371362691107717294357781532843856,95279608889941644336819401325040342300782447393902935591903223918783653334636213139754967619684474512119873889435746843149969183096143192029,2700651024622568841392742291916757959811042,780530556026401950407224535654730484128009809050852844293804064773377719745944194865504611212504447754795134002022549904889243362697561505898476,251258752172201907756677771668177686961070744418276906755604398785339101377241952658261736744379113688081636705954052176192856472046091242932838046988825288986748565917672400855039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 355399133933174141370864196278848151721140422203807672206124133356197351982178548029364015664299756672370809132528400752274294628682483003241990621105060723886316962809631590308838424079170340739172464727217101482306548353466443025890362239050029964623710091614207331145460648791869071625023849334467259059317496948425021678318434117482399693197839758399150587667338535271261423305989783290092418600629518048073765294740975498359139870168056318861415613747373165726573215763697783863744755234682310452759644726142525285903835683734853832235125764603746386725356436957901233341553828632737286189067271422468398259447808381264358145347522881431976322431216873510909218717831323970779628022634322360363650389040746824253177246070334253209287056260513778860922250859804094256637099651099671406285930855507652950566625622823972223566269936330953348634598017848022165550306864989809488542700910254242844856212432711009431965413765567704163257026055473311468729144509151661060776238052097004516659498739003368270703691601301198723119959371696310040472742631391370693066135927296219161321425874471807545584675770889683936209970001646577095498980945817155703080013658010578904355145869658409026110201578704975772736165770419800353007109807614547323936147212859356326997716263193743803546671495516244318776086195087795954309419869689881223756808638306575851573587276984910342950809367837487298226497218321141848472082450973527986362609221164189578419344465572505913470034384760068221152860542364605212653358464339263955179470110498288541684502406018982179268418642210986043184454724995850295052595717515816645795456746388141789338645188750405294355236944497119907229323206273904670651577753072779124935044290271238718975257320381370725424620999008084409489039779613534491713508873340933282838460061776212439433261229980915216538094406592163644996955940770781527050266013267630436348147096313928839648921588294393298848296177795458423353783999435829347944342850070687159847028379735984218220980801144206001126648096042018841913307700842439103310632537085788715494168418739919395373380957140582902279149478777084125169698452903289716944592766184938661243784698029756724286899956390418249424884106050117575413395737439201001929224771652341932703176645319456020509427507552620369107956357598316699023855015289258296333523401343523935665226284173259745638890849532457953398107203466533586952845528468045634743254657133726362832819113042102808881522354891444013027879192057824999584492078616264780615086299047527755043040892615684988888391216690831945594505037905433377738495316038327281950370745246317166463473122094805765608931417297228191314549465903653045450496600518223398153835747648013511643163854091305724875279421714501684276336765866603868937598691784911529713870181732112532145361823457084756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [21410109334725490907191548397939099154158919731,11770763109538004475428670007440092314862506571931815780405,2814902813908429049165974065099229397885040,55833742190501677208957829189650718840,2613538737392566026316421561435860163895553,1219657083940788582862853905121800598069531,816266682991838814392980014404776108926545421975556766083870826824,2613538739745256206019323819326205753696587,6686856667068800261558970995922648903384040078253222801764548003438924,137752015900705914540324442615327036250810906648955,2896566593230623144546912490841880675819934,173312598944797435864201181766548583802040159762891468072538334780168608559436616361257485656699048917787083829654040819724820903,369432291218759470559732152420999000829319021544514569720308546318979948449913219738168015608781334651011240745345455,855685296668601942460094853574737825232595357393460261681352644417871737519939785884380332151861397266869,2700735431817334920471100672650428567527862,3026389329664077582825325792632823814793781424492663355148767611445083737701689096095072140478235958964681828394260865465,199398154735208311964246647143263216059,99641929076147083365305826007167233558995835649672147548905920,1419776810555780594599536081031565998506312988777606906451138885193522151133048863882181506171705522509872260096804810651303569105376,2613568647537420643460547801085671073522147,816266682991796906928585326650713977315296303493753461978917446119,831382300867654955744097702847939041084274510041497443057867307954161497954137810622076352726114259432445099799286981857871317984311435563317422119123526140,789902654835818531354540267312262758386822033779375475687145349631]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63081058147354650216493786058303832652895528737263048433677606536172595507539790511137365109196673609508919674251382592094705667173185621939048028239729376107452028281757947803259080510760318045107845116135099915231841325266893910079060486365445897249932860760674371516705007267167395421861485563065244105292333295228436145295068487691863327957606996036768727760874535909206907039399288618410049803944305962220523325899317093266971157674481970276439081822972930299972976797014597118147399738892159993796102065534711918665535164768975193872818148719419877505361256036051798112480967607990136880940443716147061265000668271657874363647588288736984538995874659243723234852641776940098003413282699017071189068722264690581775399495265075095926975745321417798701192125637690721316496135690408330758088381854351928295745791891970409956026210801645213887085532971850812494380718162350432449754527191606104986765924152294803078001909848341443275912930382580361160806538858686375292341793480598123712052945158427053590566828206573072939404492230901858009588811544554713827105952544423707134659828964196569735283153777774782991696958002930877442777579080944008897234867398810758696244748688328739889734391666901634434885223387582646044592418078251560353459191456099528400366753214610816416384062311228804207703233838602203744640640937794862149199335009153898680592733546001078654150306885228468487807730855859358663721332494914886705848253646943106423673480295313420842612261763373493030866089166124235146176531743680139661350445671929616831816595747401140149384787298078811519150777447881567954520489945759089984157544937054908788307064064070866235878956249566018015539698851958962973852915655300133467097600710515937771872499145124740003360015476752541446827586710004322426729544617987504509459191112588168129634944216936872366233387541990433184254926015776223748756937242723841339025730877303902607624016294237745899341441015269201604301340693555497090731106969060086695709832468185104730803276682001049676217043416321121525357243032783939166012254693467462653013699143693584683596492464299451436344254969585159339632262791461049285940836221325414322024679508987603329645327376049177811273189007459193053166114073877235909617407485130974057056202122962402360526350177316525083384996773617690264464914391669919370037172798020485576817239104668689876880478825117420669757382357566272527848634299412838461542186168632341244902636868383750325621621876706311994386151793713038755011012066191333842146660351082795736611331323765522497513520966075109408753205999468711725863935527776466039488547153032462574918674919877850980499021708594127707995471628653610470516585735601344854839391366740078381128047756941346665727354628292468873452099517487679144310479778901396670747602245531973037572652015900208653136540037593767466190748327452621649201278597357530596247264)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [104583371753489628503549145729925718278478826994856310793715248059391679063697943983400320178057577853750919786261508314552976606885713125903,2613538739745256206019323819326205753696801,3026389329664077582825325792632823814793781424492663355148767611445083737701689096097731002177426240069957577968111952443,8067448676146727992447132227200651962097535738908455838272,900985438742169208795271192782920624634443411546513988,30992779767755925229732102632579679,21410109355993138839750198084413113446886417080,22534662389382768534097829056709053669723592272397982760838324821829078333634281794512467684038364797012762021109674502857539951463080635,24989166718027760777728454232810230,138255371325052250088146331120909689665,254147717016840938915656511939220987491010834242859072620118911997941296880495042141365059,4697647407376458083026303973708667809627183093384668981115192160193706314315216816306190744920492740916126537,37045439875956804002635,38483127561227944616151482152621406696465883901007208293295654176306842126870256159239758674160095369916080825164,2852987183338497114780108123095985757168461,751327671079381300143742187551609514912241527158022990,22123733193708084107180736111971856825422193514,11770763109538093678408134901956680582491259438317898834870,59179767377545468847032,1383075042016531646354468745133006284399549,1197407569992621795658484658882890735245172730359194559,383165542741449534703494916543023989431546056927093697,181237622322856623464274220783127761309411256509379,96426042353473640226272527959391495109624083894238692582106052,38483127561229312382132613677844326341203898180376433698968261118959347824116839628655423614320968670526564312019,38483127561227944616151482152621406696465883901007208293295654176306842126870256159239758676078556753581605757914,253898206473026326987016376494206002150,315253780981579322295512941794274563657454854843111148643471705836725247644493022309913912698241708178219409189479411,21156323113380397513052642947022467045720557881742176199193066719310208837363951903473876540699259091009884212892541444203519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 57722699236936309608831111020742215565659029884902024767439583456777147704481031452050823117079380534274392277121350714967640154958665592950215660593930717889103590173848376458992953866088357960871598569143199813836928175421906115875570827658267490792135244984696259526135476913091589385256389847504089407393540266472703179628676152434326273231730302826206126209981904029381202182398113605865247589701678164810608584942303923040197361521506214215687897908655263952810595510877013967401710111707546794151875854143923438285500443836824664915741950101641260793519990993766233074312248890326485646922824343917677157090090938386223895257423994546428120873319327159168373448083028517749995510827048139023075830854876785271472390205515652342283579139875618241617374964726637385081432961707488321567512264222381256915903423172825414856423052779914005406571342325593359621698432989175612352725962055915078602306670567262196750442543312185734942331600788320157656397441738344434494860628245650692810240713760911226829065987831421034175001284996614421649749744687746967485704282117569205812722832408194328724415385913846918577224968943773715095451790970432027743852497959425403189024659486603095222519716060242921896118097394591124268984559163299393545264767748204321728802939370958597595197893366500430602505314830850738928337352811589929233554011331502565976616668238875958370531844719385923008101890749495827762575162770363730087626368772970148396234127976708294916220010312993909402918279485536331530235990545249415596736215141114979518845024413090200169251548022186159035086996967903297127216678017156378027677110159027707497157706428468767202885097688793648133957739087923664895997498548741202401551448458727454015192060255287536592189032581786951531372067023965503606904481438415858163199271580601070248051548548248073873873787763023029732635646502273839345040511386934010300962926451636418280280671534308451582742997757950658919449209865573481800909940107102565832749955414901232515691434520780206229136294712625216468880810765195511066713074843423270597064079859956809344875290518595911207829530723707370531805917708679946844514814849478212160596992885176845740989339261765754497253973572930446500485772079167943249755185121685092834266887262707542655786891135180219208401417398128272325557134311887788732093646546567645978430889693414713112068518604782078055611626817000921221813724898011451142751071017253310761620448641747938410558060210877296935733344258356871890106177898745098483730937364028834228769756026795371654462799275926780040812378974035541150270243639621584312368126392226506736763290251278861918635692013238219648740604618182391640705867931697062419541741315506977207885333268195617377414977060803971104413147697724599020139029436026771958210630591549311082778382491240619229435724095598741273858190267335082098436848223614945985191596541749312197003249)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2613538736013263090909772663685863467066374,65892404870181389533522116709146038571093838679662483824813064,26612502229795121375705987180405770,1785934792839017548265745150998246533997579,1419776810555780594599536081031565998506284463310562855450912205971211524464773473993041288460636971282792609872928203102136370832410,10948074424081686430363650563006831058465729768387074508038964321860530998606512492871590963422268,4842063327450299544608308906917383975568993177563089701043323017503850613356087208062567068925503769727212683163152262209,70000401249179617265545655709402222001090609585962971406976920022956621194379692010974847031294043241,319035490701483668991254199925939905739,173312598944803595734509080576983526734152755206114678150742757533288638315564071729796300946541372221465865267905424939590722894,1531950526804557542039651182872208477479125025377180233320073038073503533774257803002021782884,3026389329664077582825325792632823814793781424492663355148767611445083737701689096095072383867156037602561669737985713572,20447105379826708745478924666152359,52380518932222422747205189428338877783424020477972449752858342437634813817196740117764993174852945100196006768674815450884158215121779643843472579995103,4605793212238854564760957355305882563636527419837290914770769148744958417286487193067069400271987282949547499,2783027041501647588781717530108,2085237168688872955659213967381080071906376404025222017391307710438001893534720474980636461640765052137712922222531331097404861687295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 284412315142837314961601539557436544593228606331447368948048411016959835615632182114263557711626461853191719018662671703041282385496473564554202780229966343688554814039531127567996513198394187879284548323670440546789948806668442923430198411078776300382115819428989012554934104455157963007499057851764504369731777002883913863827038173835983820038177840016649771976241826188504366423101080272508255552263248009927567556776018211647589907515765459732675993026091186016903930856508296420606932700131956275849630962536032799728683668809537888050809878314291493668538198958714560165818138459120522499864224231217255729174400852847798272714922496926772072106881875093309083361069215505641687169650235432037792171150966370424387325482245467067435210492019043671976577366854305890668745151610108283618968229086841224196468943161869808120667338104200547216503408066028802070691296556362849265557808430794757603007543961161757253182364312803707201256908864744633998439822438781576616850520336337110420557731423613919043139044091012848783212810810604799546248677004503818717297745000507728107549072241009730335869471894090915981428851684439504706823058882123196378371278111080630557509908427547662824146029104525101954385153201662039976736239538704371591013264160513457346146037715455297827030538668606322675607787242275987233719986531898004037605352048944939197279984060000311972143271786025820326203916091752710066034239750587481014732513479197292654965645749176802127286648684586447323566291955915843804558068971101360104964952238860841609884602665937486882555502633681576926978794616568150584351813199089313124031337949211490276633142189810835724977581675324906516153112436592019176178085670292600462567957242934486093004855750648546471801526046761413347556954638031319655181935053197698634810548413712148349619663339239402830763420209441992425537475705565966346601190090024127359481276602281269618935595169972793714025202082513905000207752171834296327940005286431651428261576636508165821885764201811857880258912701595334255603634744557545806884201226163456294119513121337422686998315412225606329732859234375123031915234478026166859479258197759203314673458108145474123325698467462795189637495500156001086108547389061815121843950491566317445102599233752895895691359465251326891252252902190889463109401234451273182642006221358755101369748667461385503829416630011795970995710698740504110516419518109977835848838063616939334474494244417067386000856396788389408677845701598420437880204810091490462678706810005126792934010031732563199583933561666737353325773271176556524636909620590897454731688839896154004842207603353916005899486562580899131375118501215854860648434570157374219313574075704536617208437693264161959672432047907387569029127601047372481880595590574461064038426711614162881405240508059707385734181)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [55636623165986261018125,1128539420231766321336581520519413645988427794913273360,1128539420856709871244934625880035090931749384301422097,4318229862084260611676994184758,2613538739664453407961722861058809157133895,2613619158201587310614377036147747684296300,173312598944797435864201181766548583802040159762891468072980073521120818879151816399344124165133546591272241565984513727358150274,303473439558738934466881156,2085220922743162450415745332400147575722947971258598246825510631524702847707330490130836129758501797085403644507373769420083239265972,8624598587172925009973259272582791808868945744838428537101588161753954310764918481095404022043225616857900762,4697651889600473230308478075635657855870343241550369141769975303640018848927829777126238491741406066642265849,21156333212607411266460031464833453815044584085619938316516185315266506805715518949886782926099557132985281494254438872557341,11630811632073450644854248776280698015256125472209937836145784392509902997695912124466176901988350548200770337431930896953378287881660240,1311094861052103913590155410823244009220005866848397181,9345965973689798660223384991002852375769909316944502261764445803526049267919571410729144160462726,119761323147843593144159213204640948250209712346136015274277356221876766581245204784514257571381618574,1860265065201260049100694415066023993181044528255108533676553583833937080490239940,2085220922577797571838831667657365493568002720842376955996273182956975390873112776242526491642553082843035470271579260947612959877089,21410109356659132071192969306356045965862578147,2384868323911509000618607366518694878062574,10740492094895571290729021343271438328107372888496089081841,2661936218954977514441659648934228908294408863663121102297530663339454609603127527879003691340764687567093985489216829508525943990271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 621869810220298088526179703102961325309868734908952612130171458543131970478472109603092440140015310146049977528246663468614042819704376471636467676737061882775684109482370958762371462655659456841715425899010099522883603975934772542098278795856621723996006479029190383882070881093174994248061939370665120635557929671267251065975351983358859752336918927847638751397636330082742573570757949441323857247682454137319326922231665937593515592005245496386049209590022011330306615587478776890425633599143360174439088858605631974780490149547612810435209106261268963787997669534134046456897471384548224926386932458281368255602140945596206520488437731929332684666447317783708885828158207861467915939157549365366311372703095372066331578362449732686623514262194179361467699574757605003149263977052985124458612976138404479311212812459910366977810126077050699384818952172015996968661082665650379125959184182603068223988794501498850474937740142924476719964419193034957910228623509760598902954084753178377964221581175502082073732189539012126416123092475894509325392391774655207611688281133309137722412900573673514126214917505510441835712760106978938721226156951114547984671241304713295569656239516358541626104160339484862265505142981524412080945283453146236754391055072923846991254731507396598152204200872026792832268966375195187154162699493056771816682622533568074989001234141619163014649627642738772940126854614343118389308527279602285230662313152693571795469988427257818819924909136796735671250215406656075927980676951478695442197467766093242385180410710629039936009649773741257835570867186923318036405263479296183339868474792991258084026823401865957038749328833968371540571302178517278993266951005344610078178607866732251394260397619911661571341318512936869611827073191242606523197039759618847489138129399623611315133976123074874448383083730448556165317181966923132787986469534109882824188572425403365381291602191239768863697179092330061478950882677008248779531714695627848338535594117727589775927457102691220458096156392168390533255148568729660729623296937502109387129718573053801387601245251380609172430557587223882830432765859620271289663663426027196019255414470412288765418624506613372051191914896616650656244160489902590576112425329411282550610228143431022220299738466967188286512255929247081976245118146462656781646169778779635130085561741610582851763565006570564925604780203055765533827233944339049733847407072535357293401689551825928753596686711301716297367031405123711445441329099543574808599681958743882070120194350006653012753713643265369069485550770280056188159578147977375042934206877841574955846407043312767384895977256000723608252038954767240304509183123140473144947082365438659360814372197265686218312823836420445834799975062330194515817841292134979586189960605279579413193623321035122250668555528470251289292552955514541)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [12163321420428735297595449304542124497210896715569884571707,9101175951535637017124524929516162181472479803494318305838152381976586310226131563658913693576551133375637615,2696203670101528235383751483278998521688743711030529740174245595555978,173312598944797435864201181766548583859078659069966307848312604485045349644559399606361057311863357335389994248843595432107452584,1616479282372803795285787359520555505916315525222246710,2582558973801097808244842019178697225481870170874766529687320214214435268674905827186676505316747510360533344471885130092,21410109354665290077543400791355896995496208752,173312598944797438870427443344555954964290554388473569181596959326254165168440543149676266601943097000120969375431497105935968654,2661936219037659951266138342663839028223936618777061977561270449965290328431662714748956469702731142361874032173429397990261141481893,235900885544620053750677851046642888943014896785516810207061381003040354999177332254750378969085079922022739122237183088393711942854874537722705941957073382511925635583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 318941631469247232177597890279839261767991989924786393251352071359902000767020950768223214805540023956779310599371128680994678266036062145442214588565520707839536946809455675270335448577269235463184977148896971553202535495447823304349661859778169906041948902327185308849123441029104691316983018280561108110873306376848467065902763540651518910519079925059950110766516937902283711851395108999919805605600710359179423617173613447824411599901649076099900808424963739236426050908501470400818019079229687810042625818237390589971672154527698312597755408912515682721642318926383422379272869604814978523952949961028145347715202501250006566682318012071028234538269561005666857565266356746169865280127905285338499820531587312136106494835542622486626205979408138942472540198962573369293161993818004424547455566727075191630951241425502487866109957140586181336572020966703987000842767774632754527469958194106781650656341327215007876757124757135506075925265742079179108703379961218634492822205558928091819651003775168448439291896932641008545654079434399267445568151870718882501696046783412445442426921752814722243155482812947073133125627027330235466753723147992320700389756424267980091161281513121024143410198698785628958350820053243209570221008658620856608579654360041046848825899974296393578714238171935334069789346227653326136215402575662098751988939958652325510207217956084715264400663063743917434973049127729631369330031351242048228590594395108952557595961828568458615817102565502934229748803157558124519682726928360349019947440583256298090464738462563717830716881162904868567964933182945602519133717672360981818699319318433205472532923305012714351864866028796861707940574742996824151286647513908796426870928011157741151499686461284483889028290392491526239470486449787717838884294720353140081342633695661116277285916293756890832689787502445680105169323969286930348661759808325939787620264619284181871584831270483059657482384613256853768057276048298225676283106279354587208939428837218072633029575748440196843928744084634230189168659187941244443201074022067582154985082747776576304944357915403459678141045324434267651324150712142296182418221129218615435584502060093528407750470394450037966942925351904579120050597226475286941891774994305478167583601182368954064337950181813988702875033710810986386128303643430379985228783811217641571977125018646075297120758717962606689392270158154845756746495097978205692873247411978365689465182254437145751332896494369912292579321143050030743564885076815488143425039626572127321122713720036609600055240107397501297830769364351917449905045492677770292611899929009392486636014511168339225065745157938208494053073222528033882655531559233528301756492671922655246673869431901247451040346029487679974089927565969648026144423834560054071253881461173568)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1463459569767924586406626530124551229767572079003142826295362701008344993781371583167634125929826332867522591234656952035831044938152254160808502,751328401830303414092227759957897941909822493971524166,70000401249166187898946776283151432793990125927295706825596411143986611900887307215571455042180033151,150928844997184697117336867991811211688484016584204397634087464670587877978334424847514364608610249380,1005820050748408631878374614772009533527290992633588411,4697647407376324620505693532123548267451960599754310863474573407705895423695710061940765301052056017364003616,2750661649166843589947267062475022434878309355138958077325944693930932543161793718949446915970497543427017263640318390116634072918823,1372182016887044925947309922495178231982931,101487097578741918638422489019463411765380910305898014321371347464382647704121029420974629926902892171892246671340634014142468054569694783657791759854427,18172387886909239804149229959789227824431158179810605212704919604033403943227912778652746096768559390031501454723686473117448947928411016,12163321420428735297595449304542124497210896715569884572583,315253780981579322295512941794274563657454854843111148643471705836723055258167215232748596840423279983230900016098266,24989077512599129068282976093252572,5003700207369495589255518195178173048654870677975729925934585917160160175600792043614415532796379111156045417169467157476,101487097578786575655087268070793389790336228483693345837514717366436723487604541521791982283928147621497078659238459599052432203152384249291348485090284,38483127563471518015101243570897747173904728901539495740250741423825181766495734588581144898070079667594352864247,42293909016627782431171169786717766422490845494011906823882665561527184688128198949064760361705054337632058168082767884078721765547924581543188265457523592729308155,43567447787218463023251596316355580,23729359549638095387800264731776132768156691454,6810549721626680828834164590031825265145178355769817325377367908859329985950649521366678832681492864086830025747357305069721034802772660909779606828912090819583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 35258609526539678423536232357793068007096529413604373267758905300391202733325076516652163715481906032190880259231260118332956770490032230754518005103881337470785219554991271305387146300437854123590145378152568161311572551452096822022661389451784076557019741754397980822253279865918044227225350600316926200843987126164553815974354592599076263907593240357592211667008639124681617882183072839880159114985025086399062730661211078995965778795563857334724580232104494667249565946953993171314911552163658704402317893612111613600306386777082982919905397912721775712659115982882828179238411118959044682621680795092749483611572013466629401238870228937410182809699320579056359640038025089540231547676209957399843643741187677300213748733006002135763900679506017603845895969583014140695103597055913653101181723348964347908454338644958850848880915266213759003404197851373574240417146778001778426317880863662019868575700550537201327970031281601066840532690821457305809992251830711804915649619518909270787725114369013308981609658282118370407483711640821904006352957864412382972315929947687930746201406006148253273065320307444418680726883026099417169050666356753693242131601810140306791259966527763572520439274293978328598594537856764935171627896052205918770327120024220360562841387428282607023906223916315312672806304804013534336995747801482251183956020557547966885077021090361139857931464847460957500841067619570660259467149630033232927469559111783993140212896226734702131778278951325871806810940446540950876335998565412860743317078068178498196181579615970291531073981986429301601840928520162308406129081290019310178129943929079570888059975343152945421703203892071563094452421190825482398873626784419323245663208797908112611654049157762409490147308466718805618415813924168405845182252648770646935153410537941941200887400245314001438914495405643339902596615637449204539775571770446079481147180528927383071943770607249758770623874087534076321992827839032906968496639242270791315900572830205015448571050880827861165421600740866999035287527316410614092942424434189563080148782470580558587507752746476559073023223665081853171583231146955095021195116411702057647985953235141374996176305060434637886643310278106087452899635158699516038330415053125876067263991887300722388821932585107313577251541828869976939772587017194468556300534223335503760421210798015458902793367283897660947177314087511481397652054174051896642895371579597827183542487358461917123022687927178287417131935319996271112752303629561849851899033744394462395904017378710712666273091325022576897670045850017201673692444381929556573797341874283020095740263714639351415477247720124253775247588419377251995160384485760388845411425350100908742405391095412746592611528612460510502715801584657284652884031519943148270572856556631909710395936653077121023552622256060349413475717640968778265684400)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38483127561227944616151482152621406696466657085340716387142542216396857331319240140716381450246982419825574390892,319035490701483668696016220542936820848,2662033696037162224370630804339896888305348700708287573479221374754815990021861493173231169390639296218677248587552520413889964813433,38944762012251705323402195979218042,173312598995249246232037369782437391668106140866662789331050234540565600955714189178025990120713325693613403675139398508419427453,93547390278526605701942403742290073570357656562917,93546988777994099916727408044159383988030661078251,20446768660137498339137106984250653,76931672782842597794310209830094203446314028981428938874788391137891300941377646384011554543526046875863662292060555271847851527114765554851033448033623,173312764309682169641837473845303636504585559336259814243957555194598716663177508131658378858669941250134927257876579579833560428,1393946129934457173763800562677532969348470,139936807303227946668264141046931404901971924584979278358931854544354081942809553089461289573632125178630657335034147439664129182281990712758,889040219637306297616824864785008500171589882520645052,93547390294870793949479441731888302373175064931775,2085220922577797571840334826665968247673315696692046311325617602171940880580521988718990760205985311652078477710580066696433938574830,12388244609979285217461284227652657144382860412136157630101786170686464362103791994110492088991351305813888733481276380086086954739317391270083571199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5021836619758921346445505552106705588231555391531104040943651693550209813504663606325623335885057172258632917644907320320595971300410074064347768806584991744705803598872368538646602957105723786700269670052966074910939576334528808780941734913518599989879947315265648572796718271604397116016064145294425993019475621850934738037458219966567266945380126345474338809016343094854088187845759303880648024928317767688391280558021730208710484067903255331860679463934921892351783027832327726433481798264778546758601503957468492103107384573921472977350349890325278660152417714535364680054237801183482293683237729048275989766746786801975749346875205987622610758846027149059180017119088538080162468685411580225256123146499111671831214005321084590448203254834795566434358128247797531100316478753513964814390547113251691017211058422805404500555861072029137409133989690456273411500764686699801812344641442645662294457151720635193382780174146192381510151458473692805328910589041521060499062515035115852501773049618467801803583372885099358508486038671321662804207063969608916463094695607689787922244519956750767003209969947188491997735264091765161220625960367010836444346246211501939299355175479514565919138718295062119011102502808777433753039437991066620380182331394385506986734473307270444663573015791937109405437183694231036432003591186221066900606501357165914422032045030132093761247093106267151102553279764713837744051222379183454776781485687751527693609838194917018852006604822291744333405673801839930245000525592805975932797864344049320684457998247579079822297371318661586639286845847388816944244413254775705028486606354458889818207683400779813272102772043084832305410415400993042915340293060282458818416592307975759719990285747755426360861867896039812010755097238515011938424016042296103862301694075869955939927030892002035837246759532347291463773070986873848646791177506468095890465025573512440350177842621662304008863293655521334483416826960050970207137116911459221697921578860488776720018558295249535913566511731749992068361237899655115362313265330488848667476548182871146103967784184034804066865197375300367711019909843335564190343815360086263909284367651005519844112680588394447039279693184543233363591983330075466853671834943595135389598466594721363959158289486983086646074734463917892864650486117482415173129966138802508995057898562046736140470059770078059986997992516516594099903775206743999283142048945082918769785290529869899833124410017527989073334785367810674468331627777005930900259205377718719447542113709615410060352484532280843225980717280503277197164081933139191202116297306796697330442793595074138109802341946383940023184200666617337310540872029049141367277220365014361252439891752619952882033959241777022191543561031242035197825259801808089304415481818017167798037847115192037645703622330913447685256899062241706661276562360560)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [170159439758620865990505211626076352240,8444817936343421917713920408970508266398700036979736329450288306144916522270313465005970330595085,13168039841140007493738044841929466229642734070234106408718,337644682622688424011053025839210475300,103082735376255049257254657222110203474107674033336463325974576564344997464638566905239193085732925251,2582558973801097808244842019178697225481870170874766529687320214214435268674995073727602170291011397201278888531053358939,3792994762221128570379426796821217964985516590499371975869874097545215830422661843811642138542732413517205412971238928286,5162756941629311253461294810959558969265948395394230008898273399609939874974169572831128972293138550087824836201372458662047654235928591532265811112962558111743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 799799593452641626457394956248496136906641940259165016822519964624181320448410818271326590943585124886899202370597902921088517072079698297776925210446979459954775509638469186835623817580710358371890072469147191300575026889830643564879373979100969851161930104809201079307595453821757790278258900011309997186446346724969337318078451476061548502055287971087001791030209864939032471036448459530121218756061971409335513173526428249166139363904885713597308671437414963291346208132747381553353440006842741805783776822981786812853409485895947028504098852822327083770627936757110519709553587358479404311281114744339444991706102084741692903577096015685378254351605816932067831136190721587588249329559457791076388325803428152013677521982685821902142485431729466492984152877996507085216719112693173349077484141956019163754755759448137701815267331603201369741462139149037620517325326305571317232913616772730969854465739332593163264092938127702493622585870315780163319133232974348606913435452974565990826378543796631582377393953267667872911696063772647881075527190934491642318861601331786552453583730720303962048870130789792715008176610428117709147017806165456562229686824252974636604623401102670845572622587983520538415910667790896002251565104055437914724897915538351936315185341978883497330430953653969522462011005457393342038042047718862295151508906958717052040709339814256041657457214428306307064941424419063765436048158780275841133324682322549107534723179088965972686141429718897509200361904183979311471052022616086534305411167262930903086586115128953577291758344651537188438793140694101597892385201681965860390276891935833599562788552575391466941181451186634014887134555545836942701088153979875148221230618729897812794829632985093199628592131042764283826512385927375880852066863361286170085987979051358159453642271969164760281336606882381279989565895413980147136322229006950412197965517084895725060534660418669394693668769197215893993015008837962616224614052377309140489613316565999370862302126482722103693116092855246168873212992937577476672957762715338651520353742934504296926196177937220770438597889305807475712231052794618305029676500022504021678401583869715843904078916250987315919142015432620509913403076192859858502865434988603849396537362394396191564623072108511764670398965063126686454443242604608112093992866692604501351789729031411547981914596686022322372247094968431229905980489972539659106571599372640011151986002679447649262601405735106947341344639197646397121791143422126514245309175066642243667735685946230797776260102513444222247863554591531691897983226225875970539211278313164552437708512259331906650420900938425265222095484936359648406290037763983497816723781437200441038433623647165214131833068300359088416110296899180059272681259466048103550357603644)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [48414501666974228824661925207454447173104756143768096311848974,2090766261966039201557988496025651660974928559420908013119941115791072786883199418427356626195287061576687590060728665451644273668148,315253780981579322295512941794274563657454854843111148643471705836723055258178109585645518167624183946419094671175743,285804709538551309249968111220112797764,6866406204478059493411815941750762856383396989411707170886,3990348572396546957969268246509143156263394052045338239813191970435149,315253780981579322295512941794274563657448520917091508360032324527393610157602976744581083274929151212904154285584466,541404747607975161201562491379022442872830799835996540228992086100,8438462911337139104350621743034455,573443287033250895194266533846263789885863195719651623314220622723426101440856381696392890932027580526681,7969479700605427160773240057499432276581241839099417047134,841170201253151771622541457894312700475420060507844721,201066785999354104495293240547211702688604206475938142193040814112917943282678423743476453103457686855281765492261221623404802217,4053725850858038762296699088597355756241542559390554678202452313596219336259434400128160607237101916645641764287732349076278088248315640097642054341596794188505779116552407,766339490410871281811495858849876110991234858108694807,329124415483507430701367773548929699472522230248405034465423896856,610122373412336951408214549838932898339635942230743752696767748081806314758717530824412672135106850178365366364166384607227640080390219760816276231317205324,17127557218025793139166736449185150876009218732318812597260628378060916637882768079286885607804212455662887992398459062089578675001471359,898044534257852330179969444012889707215428032389034368,187010536725200100940366440005033059898308742926926321934505550161857086870963081239966113,4119347921736432752107814469536949115692581973890472735558697845755407035494817378865701229885657282763021338322251682003350356929468523312360469646544474321319,76932172384564743882708428369326845200708794871790697373030641693320861771609301158634775263452950444780648819682557488860516150496974598409525900980670,315253780981579322295512941794274563657454854843111148643471705836723055258167217226834058674503673699463627387548122,1393946129691177179109550841260066342285790,11419370061871612415589345070790450933778100704,102681909316315939312840931952959896105602840474083,120219928964286774331285149945555292341474030989798,2838321986796511018300392982750743580123655829274642902412789388140258935203575371408826795064255161581908434927288744866372580878001003140313165806661507053293677494514175]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26422656235831367875281941579184300979431196845499676971579514730625080488987684889722054777124893578457206432215904377905929685610222125682558146841908842410344063305066125428732894078367037836626346040349886190515609204484661008182666300931585097661253857514022587962567449391772569883470048967261689820824722990512942640620254364871105058156268377075783740812058464063494115834065641387013761906983701985567032080575276476598083728926947454676552863503766100588108354382416066983684394216456365813687283260560270188295748393678668805118588248824051773082576944540025953634259257489823034107735159273248967319062916735810321062520376763196054000209275331916283386569439594190884831295919081157483644702567340929842098195422545402412901924866273956822037801917689363187543346966019325352056197005878496637294672830560100375825491984161200366181069014726189926704322764750947674982003342365975086056759905688104838263115147305342890027211648525434447990441783139025318655131466940980159313083458945912050357224994709825217089176524271640524585437199127121201766463304066450610463937036059744706484867831773960779407715211685923090893218239589644393482968535707225760617174801515543296055826113390811699939059349937235645009488911184618082980873254054609287083826542237218017702373319092760976710194395583884051057974283448685457304865152414094152010533415790984714826890222941524331681815636553789739208561463614316115291588105878972881607898856305339756381489096996379657677165251000154026976285122172449575094559197281749045152098268598037032447958946825729415308061711436708012344076454169642776945833265620515462250802526059388451464247429066902658636030867785456972556814351536865389526767750189816261124319339190476948167547311755646064755525453309805064548968643777442883803785959691963999942540719839849606886809421734631312122568158400916787449280744014776269365681157905874309048921105452165707028947577710137683291265479408266886009761065535997237756553795952663954380573556979964514180736197926500318044478744293134988448565062906162824288713705320980531657837496168045948427502713410291643756249937172147370356437722004035797241907234526730642827058642816109152023952174340617390526182299769658977826470426786431947844272844844450272227053122519581153024258525048543558669066266007133374750893867395285706085947132178028655021855794558921189310868957973935435318792715830077256738349369073313844002844743810867643397237621797982020314708622189615584668360881968917359965603208473945367949065768087394347304973690158669624578174927040712222056153991079624328022740671607710933446391577929645733531320841700355257446844223985189413551240638105499336630642852512007494087006740525819708841994154183825137612888337150430117176724184850384570976505116703360624760436603782250923861971213676869550978574886920496)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [276465658252262371508467101207235846151412817160738550905466630668,305742967216069981009046641445880345297,12550260270898470980938281461609997960672529051574590431274800989223081559217127580359959448236757,1393965406661597906656835763496990484869848,12163321420428735297595449304542124497210896715569884574426,2931641506007522030163795948251,127330109607136699003933639962227908602404847120367475992854216579313003910676840065577695,6890698620807190303723368754990975564062332635241448059622,4697647407376458083026303973708667809627277476237880418352361110400006998452055681239792657500823755914588999,22658951086449160761330883082012259320812155722,21410109347354536071001294404718816685562934095,281815159430835933474880638420690154325,329669314529122175235742891347157726039,289792231098276635867205890032291951448,291386396521124147257357148,4697647407376458083026303973708667809627183103259303532844818365401991538272264864552059197181104832515257186,82376122455637595212338924497610617785054741544337193072280379754477216736571563760136664427287927387206591394660,21410109354666588320117884711537661597291524965,72151925792462012491760301246598776886263179370476395216498173151331628333464318719347691549051038630333856297847,2613619158201587310614377630686670171550584,21410109347354536071001296618814494289926828921,315253780981572605795783735627879696449627059625306715144354034149839999105076247495253435565048916137323356898407306,21410109354665290047818331705689817092440404876,307070978227660971665649450054817362829,12163321420428646083718972002328282840433121620195009049492,10128663332593215012074589337991041958953940325781598106395745585288857073023766008686616057365207554241278875,82377443510841499452754070118879739400469492022594626205320477161467586230479686923346434202346317760599464555421,119644150667697816297870712448964899744,70000534789114556422621291996620152406432150350005020897859136230680039249112033936891481633354101665,5144641183383655208921820463789466800030750517844592857244106694851530240874939115260635166064899536357275900485501137828,30843426137232354452852513270599529051522375787486716604738432528022380458904048120794,315253780981579323115898866102043763058697916941320178012371130377958964509887451131451951778428275259734651559851007]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1310849183657487359521662186184104022424747890259671607160628958367370423141124070422560771580052373296721098363036256923176334246242104576746962478458449603097654107153697510505423880715461883514232689577076074644198966042408410605146979848811107206211815211203108582729952424349927664219205689249913797107488874228602947396145700556937626187166072286428626435862046313301111628451997509343902733364325358786373250461018060766902990253751924873808292906863571264960269398873268893137774725009891416278456728571906703171481852409091418137095375758425862216860627885060175061750732852897528013211826855019471073141688263658579227492221562983191912983741733049261029793228157288120887530785760267149837762672630109695720874985962844751783248169788483835311444096831255088230222078011995198482868770656819035756370534042603624211433507639879433937286844283245177625683814932981608750284540928971501005822842535421950017629298982121297327502301023458311120860741223027755621680831030582080836626542274371100939705106098265450531304176041109799445094839444795326642536282779736063758622783392374779892830407153833943480384265886667596251936867583751384477283912772065444609692512855161255835582852267209544371897925600973870970785709120260610359141574483450264995997941172535571191758371545816929281576676973484062867392805305238248826743772109202071680709322371495203040413253195346544946130241404778754212899086496205045829132367436793298242585339085163816052329548439939416049316466251109301185366373052317967345312405276169458255388461078448190611656600618297986716536375023850477311012441903473948101896351583550605489186960258383596624833253568355295338381694305981236586937722726083783188574005013942200152388613770341958455283364566785364059127272944264127281152775703998952378402686077617069487751841718214224746379205574158474205820426038133769744062876376077458743220178244280323818091944704685433611120182663538655462372920795212967488579108437984575082888182107282922623168674443067839525774631282593745028590444417612090617246355895701371517919899966442556331173302198320530730943093916746923254728939859656932441475988118505197161857145352502510394755855881637487611633606804345927372762001785686965330664878848257459597687827549076332205432515305992628531281809972344943192992104300703493128233384351985140560465685205268227224736600978245335898197739549552447661422418353002108476711773298464484482689659763505789189146272288691387261860946675604335964956090043522075352733980177687275325853982990956125526318464405607718927642423338038109588161251547414516113683405218579682291468740666653778703502570632497959247936304018428518618358846266576918708942996247888005198310840432090967387003271193411565653864452581391656185058784628298190671912096910954939338814220484418984444782210964536039220463886218915751517219137457569157463926931080893601137853210592)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [315253931471815871541542132576268753777055371872892064960716051675842222279269697321174744570398257010839094307173622,573443287033259043338171871790608863479880749909582950786720991870360295199251082098640038689806330475843,231612119992888053957022719568369869020320448724100743789799958520143993386311,2226977969868553171985256641780065357149517,1393965406418100028511042699046009877181775,11419359164859772804112958951801825687864620369,319035490562834384591291602528088634706,1393964077190104255686199004912708980716884,5486506054370041300660747500529882563730552149,51427927413587528697189400320639014251797329497172866394240348,8825956117616828456103078337296270420163065713756574183335252425572209707958584368313838006553382555054781804,2582558973801097853041104128130614086453475864005944656847551812094628368596013961716582338212587983544115082440336323984,136925250249538679763714365587263534486,113561286039,39665940687621533052761472482093492026687479656258109028870549492100293108349875674422673999198676971598638978146054686913959,2750661649166793138140657298113283589763909869326894951891806268480806322081182419232084078651853903618274408660967099001967632037367,3515197121272089629829813377926776350938605564371308392323759671505715520872758430747671494743518153119355731189506170048463594371035483037975711122218373199359]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 109884161801297281147877367436081768485174568196033991005904841456005406854129136058818746663232074201724332394390947650455551070279068653865452023002042868010143918185797301859672307945813178892771508782619861352489185253845843696845995144968217382019621239157092092377724549827668313380934607353882811645762458444884251591684465590696905142541645845968338518922405625181838126492275334020078429699755629568007123298817460447804378885757697028541022644562862252028050855476473798839661668873402551039948306542835062291443710989035561350478329844240489467374162905880170833973056884563819517751287763882416434527274965585733124278916753148406330988045061221053742529502307833688066449208572051822693886147470248996101561776198263689702367423246718570005554716540959994896500505445939992696737831919636614471828455389483226520654698686825011368150298713175993931658585909186925149237733674519927272291342733680010230982742966095995348292032703764837116651247492173667823257579364322624419150942606417922943890241625762965265139367262536527715562729583140987469789696518091706814390914093264432092190022405193937498917058617276387722670213054760615999872176984710191800534153866171876546303273022807148370070458881606215904183168720569550537857388141581253484686790044494126346477104348614201487000285744314178616252836641849733641646514594846814605382349900321191457550865639880156552545389984831243049897049129802719806107146042614111319551569733047759630421511497194846555037798946425221610276854523976779419123206033759567683043766953388453012890443139887991547757422405608023936461827197027899388413053162218181326775078657829774964284550292885381810481039977374973923452285419354376788882635575666041877837185525588571585247853559044954589991737735855419428030441315000299352649894746833390918112510836215945986243742439648130167952679467565033150068866514430698401231612789472436938764774425856812807614967574803489289797615124352010627702230061121455042102343445387428930258414687530003187310163075682157298744875524226490175813641749868005857415858387855122969754832343228598729107111674996258143042786641313178869891307393915609200901901850267069303162374804545310107284639393403393969778881305530716512479549127768782208101139758345969059183830553654880194535991198533999723637442945387723505772980633396219875977531543430179745409192203575900001350529376519141800090038633304231949233992551763684529943968524953195730202554687068206480315107786873458439671045848512173356396977177841116766533205566892946530535957780077018890638168146294451819629302161969120338345715690076509160429655377488068350427858857066321961835297755522344325863477771284640725618252792221820008959320868264789020698193634950746746521692955445825851447276123152523130783340290997675004525701073943579407204223224)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2351397213213395813138170530028966563745565175432445908325204718680725367491375161925880372959682281535862980691999406960525548467725,383605469997324786332954018133167726771658414648142395363762582285421468202517,390692875626734827498877239254922399519637091196782899311631503847129984718548837143247461116333570505599654281542640343474747976328145073497278047476085726037089039904,513830518704249067540428322,2582558973801097853041104128130614086453475864006717841171183463707080649171050322996215075537931502696583567262894634662,111694650966096203702588197152141438696898802048342889495344828,175756991248212582394792564435435653304616616638145,22828790444506868845452629942174091983479545516019799185216300835394756528394089903812,816221688652997866681635019691450599425826925425195283810863560394,315253931471815873456321121095531643820521478152655063384846434332507581511006177921823497816878222407955965483366098,173312598944797438870427443344555954964290554084909322689530565268233561789153330222055335276375140245510616110397915996604184376,21156363473348170115781499907217113143718825352106548070226955444638418410582468866837158788880898443324412109864531100645178,2582563900555196547335788589617241983707373901566233586778830425141590480388591182547021400367719276529503797006829303721,16588317413085965221035794367494267148267453853694823154335256792780437236616733317526081549907884,173312598944797438870427443344555954964290554084909322689530551784967410975123173820169885221836718500526687619263334602042881990,573443287033259053285911587633507746826347033397152777678027171847087801441470232104328453330312171632584,19536841309480566625143884623712328118123050953,2384868323911201980608384227362125974812618,178639515694520422376234526550163014885942292072821642597912731196037153750869431962977715139510823677294469393464546336447100843455456327662,12013268952172191723056426264733737006142227733127914854626990691857623809874173421139778428678422860284556035289727755113876872289328412423241185279]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 95247668638760850140158600121506940576269353036161861983052470092044909955942735947083922851754561707624792717752146171197470742640020478442707267931398449966796591825705928417775382787248842816195076351134280109310405914409202102106331625321772991564318978460749425747229593970196894989635197037304130566920588153645134648774897220056705972445524001501626620636942404110544886238783942219515691591582481515295124787637711708470917010668237565669245843906919281042249715566908139873113993373165022661928078318082526864661566632780721822606931977738773577048007955910751059521378772213544986973675112578736582228461483159815350589337510241683913898047916346746174276028048856830223941698145204117288383362546165990318964181394072167445841272800770829060973563276194605905705471393864075993981692151317384144488803679004625686329792592033954066665038196899698773103545887932865986369890471864139362706413178411665054289848611429571894265789861754887485803179692279599772018348997184547581435620074192357620585549091718576664378224645338093731897082370445723207104102426633015337775376812462556308158482127891202199687645138281685686489014863321883034245176159010242709432375320322999687618289191041966941664024450142513807518191811099582888403858773629057387233100032773128539087922277823772458782864914335939733178092707921267979465266948163018488599502962713930552534812958905994485340593454352532754532518254914156705271320939659657215502524618280434483071681084541776693805211904069045970580735087137745939210613988726806490489381553254543170409161665835490955726032852521304709934181250285066560322984506690995132699005424333967238632371921509068222995646674089757598049642305005619720086245871514972441156538707033533346690915540089025398021812779779515909471404794346346637485275808084943750837218180728911548276581165025099224372418129052234372831079825028925058158200776570488313201079346913605946053949741610515226586329474656628394333193030252540244741209689079235018391298173870861256436429003694053919534259379636946126159476609844853241736180192472061590945083517173772942247638402963407589807691954288377382096008098998312883498344958242418079074227196585281325028925508380348830382002144328840751516903545959938283840156795327440271174039427030397298101585372064438835469245435500568913432960174620321543739252987661411197646833099260285077522282425350749843736434083974452821904366072405808530549822450820743259597052643684587646244098693150561769664160339029328652299540662412015924444843256614749694593270865005989957111196393728991383569457774938051440264473865908487785294775968117633814958631008538117436421422931328882716039553966334354950837205757817492627998587950725621224230496215402098376681336183542581456999728222604808047195409776588831949048024368)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [21156323113378593612112725017645990596226874277943032554874334934688404660049215554219956692118740051333824172273356274513939,2504635087535698116875325618500884289173590,573443560773404659050147651569898022206183103058672779802713548866945331259363825594371473569984693352547,364893450779142356662701667380802697458,21156323113378593612112725017645990596226874277943032554874336580594917210590006130611094816582465909799903433284032363870484,413061820453128332701142640305024540525005812379742473535296223519,150928844997184697117351696616239165493761050367850291587330925042769109081956351055617276328898410926,898207642014548664569294411683620846635086637336524646764690228600733880488118962884729093738189546994100,324953301992875106842094005264849289865943491244178690126814795517837295287740506311914781797357433648749553589893235925269461488,2582558973801097853045478896627460400880611019548148062898287608261604657835209187888532426104372600713846437308327377393,2090766261966039190477527123932199177343413818632147847382676332687294822397253466546700978964239635113415070113475992580251520285181,3676045152909999188791071992791591543302274754102727864396462933903687147650890239]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1184886754869021633105009237047787494378234088836535869157261123865895385075755641842641793684174253912283114119678695867728106071045205498210015426638564293070566802410919811856052233628055501311376303201310488275336090271866791739770619721817578645189437568664040130795484664853503406597862499886369256350623163750337503379112290860246565253161103594613407701395606184193395493650842898180750359075045352891062554925478800585670946778814559607577397928657106215843419344837618968530396682557883143448633700708762450633252104930294045136059059147229188980730952322264911684414499459563141628844912616587565136681786573762843335660754290349587330590047917760545213858534829934728609770451422390630462560691427802481968269424698624720628934769476630429945215318459173370151461077503782212774126028152768580853492038355508935842501977081488197540276670529442957151110423526772534580610691005644293369531474289731080095262871325604886610629351927550092955036882681032248421668954743837169168311587875081461496162937393642007638822244733013511377555455774600528791155683920419030821401892504633598998448757136207272023346141307150519072325527733808299616645915395458961320489194928936344276484640413150429838032267259810853369791453123356062199578436712327842516414829427894777422891365909737018616130955136477605578000360603143993113221511392116667875992348516318285269996864335563050344744192598806893065071891384016333258863726213512129958811386763768652592034238862417274477830261901229964778673829216460677925562707528908373629039544583238273696540729556801993180636341549594036770640895908002888511038769507260238965970954208030913108373141187510562522293743102515297057489696400995215708012915564772229186632634408388011927731199481209654715296395391229431842472499017758796063630219442289644572839043942649484589089381302618520774556712042644754134050685917808445494483398915670780695167042910074607620994717515417003216585081198232045152302928846921791804659475930881755807184689907284555300963757761109735123872327884820927051387451387529280446440756293955296283689812371620252955677963266760271441941792530443854164855152014954638985356760415361981979253262306186365155764758707555897645917662436759780058410531335668993347177143453892796475999601283345643515584793854630052461793319372519913273541311185628957947043546132275907425789654004483110729368275387337538609928630786400046503180110045117042348522772304070965213540118580952956704466996564185461240414121428534097163631156380406971755499642236679128113899820194990684074395213811304307743788977318789888140301957603321058782722439383082600925199728007451329469301709320414056257885079770764863936500118903489224555011439457450433600094000501988468113710558264195785822884016817335401509153580678162740157740)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [315253780981579327763806656265944102350277815430507548971091731409555743039387694969377186306405479036668525263567637,2786717583557967388360916740988048337827092958498510642726599223070648990282398491,1393956765705950777303585504682211489626908,2582558973801097808244842019178697226331810049637919866622224753470194309851039078668797644710615733899770992506404191045,2075168846360031861432647157254805058918393137534601280022991447104225388951354215,10080329661889697881423468647594964091686715547031548553682473427337839516151538278338667229592459,1393945464103593967107761829447005251845004,2765985240044984320782522302457423668591501,70000401249177130467238398130029344691153134103858258469947791523254263294062318431793090376497642400,2582558973801097808244842019178697226331810049637919866623870659982726890612923704769715420441655443390621239111336442787,15239291375229596461225643872073996594921874733117772490633057816898181894684434086822,2880836241990934093353794344531906401346803824507534438886099631430016263370268212072831641970245764993557203293593259737480449571936364553233800107986055166930541073784205282703677333363814329167360892783671963376924343295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 21069271385781808712235113475380356741748103525644460427113629596085898556951991562459464627511698705929572363413421714400914981019568715045349417099824610883856296522669582606318990413834328233498118874739228877418234749229506172439359271688619981390959838973038263979549408602282403968467736402927250846008978548549039502178164344651316845542015143060602575816708026865457623661521099312074559680594662422047485340333374106318035558598396668169836332219479723394605011122034571891708018565487882690029752887033985743091420163666759077704936626206181204631251845442740691612785470924798455646863588358635084359215084539704099533944495522160663991324937880665221600708846971758736369721561259110828010583189393566562229239195686199574076704473844870277149340561090147249094719024150376718905120631569995158909632286204518515278830568473774100929862648046016111424828641489917777229701751328309450594695382324334609677181094371397583963545623920828859679566658503835348768487735684505522819073179987251429993548754561235325303957688148583320650472478891679679179426727667425954985423781201980918252793812667574728901116522845332870868942622422502412313712150074779934161496770689759476014241087970423579100315386742213540793204848842308886163744204321294365163329107061934899080539795450932390551887609512993771857487119042856779287874850611126423463016822473224213143238841088011836298098694436628342885000001814663408768618362811956837724708694513449948711831943890779025631080252686037673658037496936596411065788116139302052887058490022191547390136311808535559877334943006335272388826511158197683353855072602686686766456881696844435353678656098123660578642558773590145577325645265654956773813598629452851455035968037028147499886350281546192151422180436995918063461505161422624943520777016017828715076930405261232216396101888145217340567351673336405643804849984793581549436729604635304101962602178643514344740474649711894161475483669845683725766709551197152016404440621644943075051109972231036555155878612509550532776410843047115302075401373293005856395684298886913386057819185225042834920095014414243845891890731841593879855344018684340593508348138865566094303607063346426790141513083955554067150850735548622820588446162988968714653600775671956074651337190155843465431173239589236478645805198282306300020471738051119203995091460779316312155295364232543512703760629510308747509963519380703976678294036258400212091433730399337274785059882343521181518838623733805563246442165035155193925388064056992554116321049239269659339588345379937380885624588672755456522942852855119769995994734213492628537039036746855232312446463203986332283452809897334700482857875032872015550365039435061121751255342325619097907880447887421998808633495533433279140092935413076)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4421760376823852159091397937870617502556149772192778263925272290114693,1764106876685726631576423777107170646146269,628007956956012598745339403933044260710301127076857944033373279761926277496003129968422656681653110020150062340586724,38483127561227944616151482152621406709131748223869798580143224499675279108021528528521349686434375794623240060134,4763865307964085941245887331564,6277859093584154827386442827872334315267258994423944133886,1393956766030350492345017951502897241341189,329669314667782341148637546343317388551,2814898825169597913315702585058256305077512,1393956765137934369680390520683093888220428,24502408643805864739756103581515027,1393964077190104243595169795234551550328084,1393964075891831944042163947390046699207973,319700104560735306483553627878642367784,319700104610263788387903964244592246060,1393956765137865045038190539299735386668334,3723874771756197649870732574005,4040908328268771496990140022070,673062792117013084437997919175622921779759662640295649720181767480,324943386143256339527016230951177527728327375747760621347006528003939197130811053642538385257632063804679850562404123493044796800,315254382391991766032300875875806227380656807073496748854137240269433763128571970092298698718386926687672927296109954,329669314667782341738987463671104945539,1512254755653934479137301758643950667775434176907922215131112421488709972398488717707275578184997163551035529741716877890090472147875235874585990,1113223137263617872263160899443467181920446844330194052658109130236693758171372819177125769099977918266764,34400789148326948323602013210525098,38483127561227945283667804719963879681430397391407857192271229804971969255316748309822249021887961311137820163548,22534263222423897331553658754800682948179121579506072805724357113798102466365894937619576565021397366020394968238471515892299473437081087]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 82770412024432024466784474813265715616871723235261767988880934661302468507899773286161387542524629255164296438554681459877935553670538455308337062810010884033952539464717543678255647640359602113073559377514549095539178970985620860033240153181341618224070189846703462794885217304686374822210506305514958657571966814119232718035408215876992018185491851984853571432869269767618532124384425636499152483548509939598867869247622550131097530100500054980823975709211664698948297620870638771001797881740244267675781192165124543100365523065081280098157716794302230289591747433732735922509946751845457129902183885721512197310147791612361619924781465239391350170170268294574685970294409481830919965140609931067569230983216906826144915485445882069376650421899179581211811608989225668075584351499721722842366737363753454176510226692647920995557812667205724949049042703757861760451720605344751703604684160787713834960833778618635699627223076205861332975281517755432763307223733567974300472820944437903321238214726789248446485944351170691898295786686143920530717490065837296499954453632259189939812920685419364027147927181442302334508546351820184652344032239945296762163144049553631230058671031452665694495246388852891907858390024953116647508580875071691911030630328460349853717213444556658304177224886614824439855470563798152481799485892700690487659436049485458204243165060484501871693904720012561573526501797320982511571837030574469564502379957489078541056344067847837455348130901746657454278330779503094306351336164626356855797857468915393411462282709604709326929643653567306262101737048086510410891332059177827462241012359048128103345879961816356086251714378767091188372750938016939996819897548442592360506704998700308603603677007961670772543258171933329045073421300784383470840348893383018341449215783291177912934414839336961819384608913025404785231697479218522864481378529854552920936053940923927533695769276940252979421144277693772042684292248527211062436984824478255793115734151256653011791214221563212807232252343978508719777981858530486427665200227414364355667340638269810471073857755741191637161624481293664907351473722977412782561337591020325218322528063232079221112420917998462867176674790134483363166997832795810992998324392022590841591621173639384543710685738254076048423837425869248051263639137985922107317112894250570511218074938261884596409881736000942312386214679849652367981302268187457456607600298619411346631458663182706613787448327968604137982208548937259556094246128010737429409577858870952599118606716917492810085124391922747596195979867621215565189279863046924943071542022210546770362125688391589558152374967925111883604805005904893011168877475109733369687636801107070027493092238795953224833977819066338365390337188328555385116837002895360012564152064853730341375003584221030248650876266669140852669975375528472156816508003417649648702212197715604)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [282481720678757659090768020181928656398,266530984729338668615922335458564521489,110288580177369587211488980321342921419691874428782945764458015,337644682622678749504866590886229360160,10750260579672056728750095221348734797325024803,2765985240045132896560959587817046922903076,2218309068060961563674156360975868614335018786392162967248894706496654713888825909669734836010836078062446279569282069459667159367206,21156343299520997653554807094177975754713217422831503229336214029464651987541269469765141871836271570242350909407680901365288,12138131023879447539293198248990557295501282701373252648491,95279699800249793492764914236791795109949526884918360549460939140546099935254594152840581767254511509641909404380575563548303339193132138037,1432929087064596832416953728293514852494536842956799368151494918591445236494925871334959504026187016419995282550145078912126630059772871102381627,610769579171677899308206703235692212954763972408871703624507522611167416489520561745846201640488428388404997952060991,330333928368543799853347220787399441987,367552312547666952112007041578740235844,1393956763515014750149148800256647865450059,93547390294870793949380388392644406359514749615696,70000468039519685108460448770313703630325542902698500491890165633116849911882466643530890044793110100,51428172639812465284869127522950247651414364771373839093382764,21156323113378593593764736089725418503339457123760052032726597781676987659744910429882928498084683216995092612341187196599938,6277853105445857589608411659798918483145862197873677647494,6394106314968284777735983396083552125976656342303930596385931502039794896693788461414788613382884286778502485139948202864102612562532174927533031053,139940078105220744210468305268738848889044838343942241522878458499239035726337608864933832036484377793342782890766625720952057427722655350440,469325658066923118673990088113185330920793804489489922018402711690982415311111151400466934732838447909726842212655635638112374025335332646037923432908308145,139940078105220744210468305268738848889045932102873086971175193992005153817648159032146200277451665536454010092575940882622635185101470809814,2475955251568475747128302346130509630056039266013324205349272517417983603968911105074276460605482365850624685691772347828106187726815879989833941166824408231777625446661857,573443287033259043338171871790608863668616833232148685668801922713285375760923522937283375638957923614435,1393964741803904037839017491548449445461734,6277859095411031874050071475686362684760521347973045239536,75532365903333280333366999700600766712222468672340409669959416,592332057250301300586016696869563622337404525786872359328650358736120942138700002975692190145200728542046393724518139,19536841309480566674662699991572169336125341436,766340952447829967247393343042338171683244225290321661,55636695267561569369855,135891496248000227090740053369837123541254917765167401166266515205419105016030966645769496850323750658,1588433592294822705273651856501463209348487482574782632321576874278594417015379181495043657987221229558832014903411263241074079828040952024514309,10202055287484611488297515984288033403659604571613739807559096373190641808021760538608140172079328097117880071,573443287033259043338171871790608863479880748704183252173647786412929281570204261730996791293652355891037,52380518932220188899213175980716459032009337097581796741817985942246882911242996207003594678931278143930935077497673249761172476997635801949004040879971,38483127561227944616151482152621406696466657085330842556354118768902308994066159373239217621377387326623849758668,38483127572430496683365943229258346990802396682745427656712490140997678687049882952206166068163488052138092281839,12782367062790069677678491474865036517745818712957389507065369426554965914421656391569624485353575652852989488943017783794215341765379272210842986864573306190701697211057461435925799223295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 62252647136452000222034109130943066762620742819148228035994148106296670089316924641620919104560756051702719026800412910875137830860840639050506109463896408776930597205011746768166478290398045086460970814123765728708233103452996535764949643358298731849394272996408297359345197300703999456113881719880222157802326643454712648602774080951019629478676065366402008286948308458995878156747734572327633677762338872829654580557483477458084828388085186975303505740718664317067847087981501588206989394195424998960438449478663458552767668532123892401079131292321783701762107501200608404113855363757769050965323824919633195873504387332955945856591634965448269345149747990610583785647771093144402691755011703928190706313386390924153953413644497717200278255692981646423772992785587563490414131847555690106398767092401966379529691478651703716957658452442526320073865422556678753561474459789285812625738348239885402771208055602945943750443674880480425764543301150607266971567361856582339380618915849199137494026249322569058706511627614232948248218393761981532699051051299108589420086466549943097801573956905778453496535032008524304306678392928301972014923913567601564351326030917014404670601899821357492969250183133088899151398596593721641720075406452090029427688867676377410859251678346040993118861570070650661232950986620141717389522076105236077919225268403096134614293641335273627713279032436141875481317997925456298095756324458947685053486826621247743589306575134399801878853443150541275927728017508143431606644414326439032334696570834858125885398742102116684269676927226853667825295803859241779047230445417461411992531933424369343103065694527169748585919408296434482632513926061901340894465501132191610066342767153542149867637649016420168800911855756258327484832935295861847373141517347733041197431949419984734247503561388691831006632379699922234602655530003727890311780339982122841425046685091931770117988871177971927641258965689172938944510437932980951057557311331429902358151632072698306486381012168504086049313736281555633030712461285448882628677962158400570763272148684272217235077409894187725994469054525936232087533381529362980585095801080715052492914632008739924847022750413016644035533935790050604319814760071270163320057459195475799593459205993960194660542354671709356073994181238577938740137121169364349587017627623004536722917908491532937983217614966822568517213200661074184062303794377497153748306470167633521018529222845598062885719672499603479702946536441035655767675188315419791211780469457028052746787226572063435478530864154519622144545621307755634503255154646426146651986308172466290759631853122720448000808309726091351537311575008036438051187638308851969141726017753409426463295175163173762258379562175680559282394264947166936326281032591762944329684034501057364357066530050598190842238424141947063397782977689395467927290919320761773571283821343371280091820733128108676454130709336849514514164)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [105444669044549051987194749426366784142594962966330100571381104190999235106323477016199203,4697647407376458083026303973708667809627277476236675116739452252276463591948590071668113253656182841537577052,1393964741804092232530282720486709963210860,766340952135603190280122819364740923813062074721911053,4697647407376458083026303973708667809627277476236675043179666290713798390747932768453272439956704976724672862,52380518932220188899213175980716459032009337097581797015224310242343593072690438841626176576070119839597947921248149915149778845928820730277391346287038,463012055935196358688894872658840083616383403085054329190145259003807928565148682269192254258694916574645493342257642,40988052623969214232871794303789130456074435428251833203221016344273728048077111659930469397622014938659727447057548746179071]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 295462915711715941074514990715072228745025408123063840866208729762795759565843690804520100817265165780813822603689643090450721054176708881288053470293406168577542329790454744930153135552675586571247134174162260206408038045519282675261729526619209998794749473519385089661017297009652016109652209767046889126295048172938917123821670216082628238690973495690303799402610223813648015864037984691388657427759668322297530500921963404848754223854227359442340059296172640409569316839235487607028330621317319246824278715991740785371426665949301964081035393405831088000632221164761336373586438490894384511514050465663719225314420944514743236846598716142310016793082268227234088356464284358766542480625815877970793746334855488833908723153128369155779608730662615468880746720778204464702828662098614147806613507846638657253388752041400107057952178266399091322284104707072216337030136182637154709797912394593795784163585654459970697749473146614693576559605260248826309998363677085986403673022646516085741596789644549315364645239234917511761734422773985028737541311562715999018119846878199692176148323341740734360985806336837222711433198906968584349546954306545592750177147849874295023230052324676997087433292296753373150163837537346163679962885262260688171754590262641594713411844367046247166727720605849937887506606934064069232910904034164857734705295917028009653938944585760009895893416919241239874254084877354221048861120073143204772114930139964423650270904193116071073961804669709840597223318828315542337381967826413988155734031394996968876772815761978518846987609357854211298200249981840881261896956216220446189538389813145660942868214066806872829602021819697541184628666266375230905085640038784250804842002856541428500258567586680861429424547055150789190448744790188469014039901099316913680525955679777085272030734844186559342412893516093639760969243073315617059393751906167299785775800221771918096888419857626503923214744970376980729823974714352534222551751614155251703758080759570598575829041929701416230445694997250661714169675733095667794943239970619523566657675440525156135540228223095344853448075830737095869916653027630341037584302890956983312629559068373569524054853866422150753228295281869312223927039735914065205756256818856499789484201748642171833270025250657130882150010616672599739724248723681293643372602942684038786327538138228914647115407715238521015781711854250397507649703039044146768194102858474873988600808818950361977686266096925155830528348961784340796745990465883395492881228563988825043390796862938612533573257231606666610258079279057281581082629425329532760068436613115069758989029626515461484749849227164324615406968805334542689008598859796491262481553354183459365131967749076864641613414803145384950585266937390904512572653151940938640365009532707816335406292)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [163134164468084302477205605299943791722596606304252493816700579301087335622986912827032086,335792636713133739873207234700808325348672881844196895958956077045922875084299829402449268863595260504916218402272701027681256105,70000401249177129313741683568189558530258880457053619650103489552359531441675324918334540659457901510,751327671079381300143742187551607743700505094623708103,135891496248000227090725227458513036478606981969467991280403626627251464334930422948278155838667375561,573443287033307942148857948078331560883567589510952721282983092886963583323669364002527546922453088027596,4763885865754938757151812830158,909445189592733621203894850682007552929577619110225184200590161449868275688945303048132589545112666325969,43568279745794466123430011376780242,51428221664703630539359032770744823968968429388114465771537369,170161630516359266590267429802266477532,38483127561229312382132613677844326341203898180376433698968261118959347824116839628655423614320968670526564320221,40891873363221060687869437495919582,40891873363220617767747731477677023,21156353386435786421046563824051464062753616535209949555493089303951611635741649690318122519771285699756226126461477536351201,1350324848062409468033477952073637917901794,674840530552524248875542277650601971750197502410517176533128849239159379094568472697901849698974154896348304675390438,18824324433768419273541641257108455,173312599025509987291610249936653785384458286246752123686905274529744955721827902599915821981546613580543186837290102606735819755,6394109367273267344723910173674938424365018024737454145133428115767705040558546390565019303301484762705461820573069214586727175208302896994093581303,62542426296546485714456028494871429110480236206085138114736647374577383265034989650423155378251977979061930653962415607319860851120598040794940614225839651178791935]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 39893715280772334171124523879458683830405315427343749414296712272840429533890043793103290269712511352523295677461331726369108350176750426309933136870047379972762690195229046985942477505415866949275310101175326470908822135139658759127482881156690295397930856986224410831045997941339279286341833018321433041482154614314426188189974668910559449473964237968426977680581856920352297028291141768938141850312087608864365085638976934642778058916398788075284653041661154505260947888406914927634448615871647664949571921128985185336288777208636410233315465995419991568076323725617328459513041631211356004007807117302711791890380434706942025845834101785675980399813154780083588496352237988423831538047790062356540702375358177416769283133510411846781164948122057592345202125312864996272825592053551300965237531803657617256915573680883361324723147278891907412141149076490916662161817789952667153097800819217666450461169234237496716250736748138101381885244398960203957847795241264738906560029306707996298508719392994498950453669824021521145054403101118734028481830090004323435140813000662385816776873418577344180191912606690358169126596987945024107587240560144861094491400993724912468922357086234405273914542527073237202085966962354993016014484108909834087869400160737709737583148631490851536703469160922411201003949129255766053919746214812629472780245243154708951115148940330006543154106606713812012057181399591716594371327796722378636231908997428296976845862828121032148408506196547141914852521463640875677789446018734299095063037147953682930813862079875762555851044496037452694301502979599972245812586499994174458384123236142090089665612847629037791613692642984304111553022228145529986941545262251754738431122787008325432052483648068522844170260660634736571036629288978850901768312807742772295001003298063965669307776846932285479013516244659993522445119651605319149834026989217328517039297025747572213850875311530804405280365268232338209377301310740110044785838249616758377947473315003396299199785186365612502178288611564704185977955654407407708578091118953766300438792867463301251913952323819655311324379613955045337111534450573918828768112930022568590056669085423664247585835059081493963112558556530066447843018098132066518545909779904094143528199877601238172934749800522179202401112149659313404982226320673297319835278494454086989640942739978957098544443837779260156723506367985177357716600119129828143573593306074518146831377437104793991301184098424794752602581260305565213640803381472310822586624342167021691743425362031182794448975205488710541278036836981141970847906637952164287699042277580099500343218564209487356106634860930276120852084159684454850611319434790923605350647647526706472775350695587898020967840992618328871439182451652478731601632072741358148756962864465749918164745504613625602345010831595510683856867162966670768396)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [464428273222449765884010418963303320642891685978538397352382124278420912282573251216395091115012511493149187324194694795436472834562858154529876828579265121007849817114,6590634855550513600205399262990961407305320447900880984938315171524252408057489132797879583210060046962706010859986920028778458400902293174088071805435701478431,173312599025509987291610249936653785384458286246752122781506527847542189665835488553142085494334253178988679807121035880621098017,101243374644417911974773002724885033430912794861239999359173667,4697647408470550822967141881775479395917858097957974844817834172647270821865938585524047340179884610609169444,40891873370475058327414981573395493,173312599015423074306468375223645459267898642557954459771110433353505570433558400988942872679760582064926951826995748330765665330,2384860347001764141235620428828700319630390,164834576129963658044454643739103904826,21410109352008132328548052965730038680637817915,1350324848062409468033477879998450888623164,1419776810638553843201102993249326803447250396695043578330913402553784377070744354695034119633964716543613361332349786365179239023681,1393962083348110566216490481012527424357444,345588330622496736121295956613641338128826677867580134915590033944062770627655,96426091393336794788851540230116442001113617734973190889292876,23079880309677371784065674403917105753992715262115243363926919861680138411714961840180593441665063051281990860469535794990115482658948483,315253781110046607233121347693418200245220497763581770798381343246658649812453129225970439205334931534950694492685717,199398155062071636493300245821100705175,2582558974853501817653001271395097828513559645068962288049989766623862451386455012269720970159102771897492070543013299689,16862436444478277249853902147334956815184382068537332227186439012506885547595035295783817161670980695604248745972738902095224721191874552565158890946497788020357026871449450170267273217535]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3529648857923597739207340204092567207081714650385132662261302293232605275017483415870321815199663030290046311993344295873783391934052540120408741610770436067156624962589039868849963305871320813236918222179129466070840375641151244625949612454823946579323718357898470541825979706770538779833071040797749673086922039851054273751724848352207749071653392087285093271543054434182385248346561590269976685947796091683444695125837198881298663732375996891719514267996515890607456304084069332701582027102958582298460693694317776753767248828558991288113074436667680581719270553555799659615442615384520945038888334767296819453694316698293838585254708009124078275097259789698932871993144055807367595652745266158177367610708509635668845306605110300895219186261974070636452822707135270041345945687748061391892732751553080512608052352942152959142283753084810435260261463162126743694741238521794553564565292512981324764208189801652007711871142861510525674869535442950709651331304765175425632881196072828250881128390544267689857932720661725951913133746885001703383455412653970927442154549192031424499821350300960855410292411411107060285519972398833748507606345233859822429196829418084172382555492730736333110741470040337864262305936635732496116350938088433595278262895655686993212668640440818228229639530157122115391206082934797756154109878304496374290948341648657046675406416650641689656205140704591734003814622324539393095052921496899496060118066455839370399315291347658935012570135101876250247664305490307714364411694162368456975591440472484949613993786796810839320816963150286131951333130544936444218070580561065308212401231464066233854243343023242035502691631344976032145004875132810805605878939411348355409875607627557085817559575030785930761257392714509718862949114495148787134251731623101299120502477890550040122892365382729993153776348096213015729641833880549977416747818120960140487310288936565090704527972442462142200372940705594207415882360256871387330938335188249932744749367801721298198527270130256808568664575535470881940318492969185625185289856275884096585637618581354586066601880446593472856371007193150183482471764906085061919160395817669068734889945107170022522927827488655805589037600252379246947909045856306890455218435423212710772570180792498597536948129349276052863346089315468734850707750163039290058296088070655248601894031027900220414212950197114732324242112835929386478620808083555200003701028906041756593697637359384139763687270335688427105199070431568302915472987383281851091576649258966562425429102337163677740127146830290315070375157266681277252388785322159270201704248366075109831863393822251874615554038824802121755244547152271656788181508101571144367416467238014842162740215350477854617086345002041451188828909292781836051568134053054911929610140815158691583307263989720750602796658723700363136)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [101243374650404222904298723428123023736822868875384370867816258,184593778523950035015269172160250576406731344678531330227462959893436345293556519821180604929889820708512079060316294526189925346497949452109,2582558973801281332931203753171021999707524183834116726628472040560773361600653191693638426463432901183563812504831805269,1568460177171815787977549467101376294105667460831463256,11630811637489482318231431461390566140989776703675700123929593635064110063689391772013926766776326118559016007230660914078948722674780003,573443287033259043338171871790608863668616833232148697642154086546707533144611514965432014170185281947514,13756991070404423017227101330862697636712254189643585243005,1463468507612890145123597095372474222417431114739012826791395190715170292487524149910485733321337102661829424953275859750577119131095994974357401,2582558974853501817653001271391021269519623818376911924250816963101352306381212227738489575527415917915410129527716825075,103124192710453555319019115658807208994251038541935894129497444588092618714761077218867074019268041700366046790626926197994970311849511740705369358190591]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 87066331187503080652626124085337567549709923498704096179635673717380444975134001745414483066018004542941557143842356589810717763760018082949156873053730396333588290786635078869632414277759326858937332058950137556522018058414072752619343322179823213604171271856866884060789471720838608851865690458930870439150213765292394733761008847178634824654543285553516086183185103663369072278061484805908031565010305036031559018934446418760254723032766759795573219540482352169154818336421435655530290147731411196551867804587822998362697749111536415637407125406736791153489967047393239771309287259245679726270899098098447940577914976558068053129251565503059546126194404956400983396676619216833133730698237160331745693320069277859832316208032523585233180632168939118029236051536861330759416910120470014506938551748443692295656703031692196730266181695499088392479260630731940756045440153305889281259626148407803308948901982822688807841545373877525661524350268069126160667153693948002870973836899798684086749694585431201849400467427735999190267571720583182451265562605683668378915645382424491144031411877261857860426412838113854856095314930011595401778119870258255013156794644105278472201876054286173323037932729453503352933460105435355922416047689954161860849451541398231561351576824203022453499652451771056832292113773145393559798618670082246921486013114571513021423406832832308721520497897864522629347349697752405229196446945218628478496596432080280254676920851114441143423594710173990553866004641868735247149468759800079317560679790400035148747287055319770974881467144486914240918353345023644971669780544195714861761775682228206089606551126132057866512778683996192525147709233741439362915273404700073105298946752851002625923540859837079421706176816434840412910717119489846398233099026955974343347939594224152063647303447484201996252926577485957575902506670165543919058668325413445005396465723812169542134728299857092521991427340894510843033877595526623648639172196228442193696765416952369544598558283096313046390141703998266967961469386823188254865094554324587186222304875151404827755632550284151185191725947328067961428341891635602429139336547657808554901720067793858531769675246678816921015670558834109866446329595899199113648298081608644554552667388686025915967846775380496052192908640379846321650877568297664157104804215036646114305965584046104400114003496234277917712066759144266496655309240468196446896723688376062570674178002874148248802997544412936294375115594792525081824130303159146270250752960955610760137841490672573186422890713124991739739889786939971844152001028837702450341080338381942135854129607865138962965677576869224291199879876925435484560939811471789624844145980636269859793975806979763762845845646337779674537589961691386900160498509816474777825059227024117182731850433954428)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [70000401249177129313741683568189558553297953275408775105653438011910907320497676860680003233259833565,291121621600939686994600926771278465246,267787759967636201095299427116138935015152182516463883859639852984149794212122,329669314529125799799556358218620356893,196739374185507006538154966090040592671,187570909938670256374739701915561779894993272490993230771194982069044499014427816528519524489330631336539480014183054129574303452651876731171,39025842159663912832798994772085028,39025802539538764544377594546571557,170161386968974397786520197697609255207,653419913575714596765505564613201579067691,330333928606234330549138354308486154551,96422560520620407520118613431797401303173022477127324013316412,40891873370475058327414983989315911,359576863383890665794647245082156157257,82978670913734696546782080785423413170696505469310215814356202350762565293672368199064567722636472548249076189517,780530556344471541930670028602670209508870642016424291801759043329010704196845891483745771353637807277496494443359740196829738084534484260211039,1393962082049838266670568543180297231157624,238730696710379589884239650851905153261030995275484751829662894137987435851580457672821124,1463414912705854575892905181200762519413369477130486720711636120126867807890012877154493222597866955375155259842699507989057891470251034864109986,1393961418734112673763423393083704302389738,40988052623969214324616219799641010394121883837700710829089175191090615917043803789923137951444021590518784413444181151828479]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4169014367582853708442883133119868709019429126261381440158922136726312208271513912279163076208411388252155335931898701325541587361116890743181722507063282490421153594873735313892416509794417507453269396985837907914318996511148687342630503844777397691305745378136361959039139642668959812430436462739396647343958513658070626869069118727187924411426293698412789225986018731324972963542779693887106182980590064255422489172708950278119486141588275359586284694872673627541839862353183638766644667689328166857528499560386951716045109879617106439745930608956163792555031822634236878010066449572959772763629539387273709951612689320783519897401287107091622105965615223164678403519972895993127119300812203302741959508925810042524043408027994969203792282043276493099215244067170608959753515981669429341207363351465070072288359535283126643916518453345005543350690333237180566873672016328355944580007679406274552116292218280087905000978744591242986656968736740802625247173164895240738230461983662837143905249647493185975079660759142212441136441842328761953739548268161977570774922547358350613992562986162298623940554271970089037004837967037879093623292256290674213159328986261206841285713551326840353440346421421017832139842077718252896478901939937133315152149647779165450551338000312063805453817518680047073273608686269187881063476095725173258154322485771681872429481039241683887071995038827528058993613818324635104351934606414046852627967950913782290462718395125988401453330293403116401701830244970853818058900079680128045796906742007530831458897082151568400857713616473544408472454607538991497930099856100848598166748006000877994216550990429832196552458636805056858483944927866861647186532462572223366273850732843533946415993623077342963848950803258883474556177389773246206382147616858849303160148791378498323803549627886119282539704767142189786442758334930370080986040621919002238635278151039985477573695639329877002645164538591437713541543557016939598836364546870661089874542511679651943644008166631654639905019896274859674340423139252140369394754804335439243058732667138488073285394659116990471557739242629114047657386149942047809550421357960800546105593335895727129273468609995417142479958657969013451960768672825365368364792633405595082785703840058429447627716078798056511900082856905050004683369567408377985027456432765828435538416657468685676908949067311746776754389707677533184682559936203860094916206913149124795710646736038760476675939978901087566733671376135009063723973722998783785907435501496054518806593275390673814296118924518121426934050493632233194595343835874080436027966928799237670675947786595485625487246558866805453373970244582965616692082748582491759012383446039651396810494437665722535847710543744294014639622670804425251840764198918322830706531535611867038244981139967578686161148199920213255901074134939786409603518857355335828168)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [573443287033259053284940193890987033865285683652809323358823913221288263302524396742866050857240595909126,38483127561228765569439193222024793832904194208276497101828247719484935779055561475230943126781441071286664776217,267787759967636201095593759059858881974575408540260069055509914172874180119116,9101175951535870697745079300336381356308357124549434978463519276357610856750042463833398307103025700572088984,26693433875177055782872335297825437,329669314608361218967845494937888508575,15822062327619760435636608608520878,131516994798438183831330321274352247977922113156442097770519581031758353260507941312199065697341950646,13630809339457348391521168549595831,70000534789118537194304120049663944217256887274162700068799631816653190353050394667386199210497428159,163009575789455820386014135216072241892528300258269290741549737757620266206500486229436941249983316884090684353654725414274196270320197520071,184600320100204870308616289633447208541500226710843706209120532921768067272613474316428202716415381870664329041089556184440894411885886589727,12737514617334294809572635291718747948763487683876811754786508969313483665050147455865552798846204098565042367502506389335009005714116141892818717490,51428270743480363080392034956866204593738864398091830021868342,184600320100204870308616289633447208541500226710843706209120532921768067272613474316428202713857441756785526605796385261306690467539693620031,670442777115988522792145876900107601652620298284970982896000995254391962427767998057432661461659222452036375437110184361551046803245035619193099434040871757,29141930750778758530790973004382953278934447654574746645856192508180341514850544700242,28796494830869175351340516940663582111884870118072346259972072048943213770556204163025261348122995952046774459366621953497946534733440343207133958207521305600838541,1439801272305357481624524055694912056363528379039828913,22534667934722404772605914840186728098042554179293091113254900488301525352068503883600206127141531903219928253434952351525675585568361419,170161386968974397786844564626141236186,5003424393025470658928217201492850127630584560407336240539956380874666021713292305702616875313767094039184255561481964518,2661936219202923947157638830212526857652614433219659931287843164172309920487902720847052953446756762591467283865549566276576735251451,12163324413583820877000052871269143600900480096719752154110,1571582313523692519163159495315921755189889878248770559]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 5691263508327038771890060081873035363629960833548555026341423195859902715131996752162133426123554903881902291759981071702468196466953127396916645648478477026270755979986620730858544979959690751611015556421510940404816743846705750736660152034436537368947968291591381376045032729711440089746494623114665712555530110797040561377139464264616465799212716741763172699695255377796419803518977215407237070495008251450752480590256747471237666094702400190843830502081623897035142704658174857435391858410762371228525972371964017313410148867352885135175667925653092939421236520077185275571376869260047524547153516170741360775138808380972030831706788602816822002887423598830513418025420073276007369599651881405742859278417116256404719392424779573471790126496702462866861025270832946234521822615323032149643802432527402574164892565010209285691966468951712141622078745230441589465935241941661522533363352007267724578260881978316840232416450932913386886852447623151854990991551710241601537411106665048614025924363218213924091780755061399049557592042711940491211686031835947484329805401141993691629124499554767563163211807635765186740954298860796127956694937427672765232470534563821064774479692580500632556631838271703854549859295431112025220732565046679060064060900901960475437600728633818018838499906214586656461644408298737320855881498361438173048065848385487840206682985937328075915965402753211848206819330153294762195790272984987997187404183787313457254019931434285413046269838596179555055065223291881278893360655839032504314163684650359031130335293884439873152183432029125366376751547725233583961646376581523551631873911188179602227693808830175942015368471945864341331249195415068053110318377188500420480184497240145718247843707281765914745266561701598283603432683252542123568192293809073450435301086032305537861791394001047991884089111092436883535271701769361490686742079196522292963630612096752893763702597472192347377366423738046520169503563507289512231085524052653365351824139785955956229885652291078096281447156213511760375132564074112580441047136809031237718506751857746261809078802560819647898957856684482771035074680769775872898076626215753455826377271786888333800337587783977987502231331646621979348724531993194448687926421107230207077489066027391304937439291543689858471825743886735031579432769974374407214941549169240562109265565520616386272656428703914034858356234917037589598286580961724898353595798728604897805718864826541210743271369063801884504776583292398803124293917781665204111084926490709628261538353807502391563209808116746103833605365553207411064986270409856771685866461972402760714657726145001218803517990233552491109015682940457995340658623712860717966489136558566887345364846000142038677261420423262579109166802289354123397891529266434306241294726207525545276268046122778461014419521429171421400422776080844139005172122216673837321439260563771297560)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [70000401249177130527946801012083378157383506305274575605325152050293499915258803103264247506888936801,573444107586085859279037872383533145352330167880169611247649248373920253073906523403849377807597802999184,573444380992459056695010843191617236535009723720954050881851109752695626569167971722321952228844568333734,40891873370475058129214818943225267,573443287033259043338171871790608863479880748704183225232691979264397613133028976647214443519527172033979,1897368297116772512667514853551684724750832795947819961299843425721574184716619212,21156363473348170207508004437161132848683238106376086665894006837662515593124929833850294355209418371223225304554200652434910,1419779519067570676877475609367088041534856759252263021234192216319261131924870906265697303978808133566192926662841182113541547904511]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 153117912246965566090904545758789708133659622114456453213942384870257807645617729599952942164098447705429858176170843918969869210573244835300896530805624720912769558276891886526904204810653628975250889230836466674803383314811781964708346515768006748690913853049263364334428540156742734676639170224686194135796967045576980054142750312042119086249892752894964793361494646400921503389243509413684416073428055085484007723623606973473316881829060251687548218901384957418977980303354807960043842103879387529363902015879732202480248655334564458527863160182218326866744020564917513162079849049760377489086890226423745794783386943105306048751352211444151237535383517501082152017147058839899953875936855599123623191118612248271708106708384707422002140917316364366091295034664119475382963998530125352975519534762257335637117299726193348530269296048394596847583194107263054804318459809002632591883998284201043268436046650945652625746401371612123156291087820025076622393924858800853872626937782460575342366799889461284048645586904774328185665335348891166100307679893964823540656257073198413385695559400272758509645940779451645488651770221252979249048714823239046302470485004327091236579257399566136680196297825376553156013419368865295385454451193974685108762203458313321033271052152385982231508022519875810788174780379188433111115644192970504818421357233124066413315002612074118410268677758238572780485427209448798968293098378772910896726874276892895999817271980728035016108392588727830173462097105273042244092426364851286305643505791622648924956327591175587640525408986829589740257385375500512823710526634086444785351652415651136683865126892682778710542610660556320626912378758916980241284202851643402208405891178995052467161658943296852097820662398900751405801113087018178407782157298059469602846070122596968731991630299054428972760970967533426370015374218378567379510934679242423327278722351331606074802141688273778872480259310962112772609772962050549919771145488494817572200827356165471574411388712010608198979837964458827147769060190718098834010423654991716172339061967069088361192518980419361948758221850664419202181008654721890498573515237110113725543907878551594711665215893672746085496697251132400989797216915655728564177151172327246982003799459916365306898857658861581195762067733551036693224884758288123358512290450812056143226983466561068319098594983886245331007314749697041383588719028126990530712694609150132113122940987290795692081877382463724895563609777016816931688178142327568460372477592505102744795140728546371805705316976467640357121929681179658092361097654745795987527241493678365147786947240591809136450024784014909454870905855147803067347832567016861136549990339917905111455039804970343433173089110061931600740315859768261177378054737425599948)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [8544970855612442543181357857445014469025742243292677778460079326310612797256009561223802315198087]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 136 s31 19968 (Replay.Compact.unpack 136 19968 20575605581782137190726852678283698596839200123259898814534628955590125408014668137987666960351817977487333534991270995333336554793899988875787528824784086107828411524786572496880595904574825476016250540795583598359912243283003745637368696972360689897250603692446068545454864109253817822872961320114439702531231858698819175341727444299109110668166916601685631324812346878334521510811252026872490627811391402146628745058944915073946990016221567891411926202922485290329001830125912653055342844997544631327160813361041824099768158004011051181280886105984859920201560869494138184026044980653353897675130869315819015241438482367461780516517407285737728576124529831215542742483307763886627011369704157843233983915882586046395651326512)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119414125935791509677931629027327193075115884236880092731511973026506693738504 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))))) 20103
  rw [show get s32 20103 = 119414125935791509677931629027327193075115884236880092731511973026506693738504 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119414125935791509677931629027327193075115884236880092731511973026506693738504)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b96 : f 96 = true)
    (b100 : f 100 = false)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119414125935791509677931629027327193075115884236880092731511973026506693738504 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (119414125935791509677931629027327193075115884236880092731511973026506693738504 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=84 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=145 ∨ z.val=155 ∨ z.val=172 ∨ z.val=176 ∨ z.val=193 ∨ z.val=200 ∨ z.val=205 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b36,b38,b42,b48,b49,b56,b61,b65,b72,b77,b86,b88,b96,b100,b102,b113,b120,b125,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b42 : total t p u 42 = false := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = false := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b88 : total t p u 88 = false := by
    have eq : total t p u 88 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b100 : total t p u 100 = false := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b36 b38 b42 b48 b49 b56 b61 b65 b72 b77 b86 b88 b96 b100 b102 b113 b120 b125 b128
