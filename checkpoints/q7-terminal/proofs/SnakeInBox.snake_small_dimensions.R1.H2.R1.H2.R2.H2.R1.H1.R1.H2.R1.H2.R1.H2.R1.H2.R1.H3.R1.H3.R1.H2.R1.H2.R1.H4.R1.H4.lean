import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4342031)) (.fork (leaf 9346855575561) (leaf 18143082831885))) (.fork (.fork (leaf 44531361898509) (leaf 79715733987341)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 683387635040142859982382211090)) (.fork (leaf 4342037) (leaf 688339998553290462583100424198))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374825) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96210421866511) (leaf 96214716899367)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 98410250543155) (leaf 31339638579221))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 34638307680295))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 35737953558569) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 772530199529286403885239795736)) (.fork (leaf 4276537) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (leaf 4243781))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 69826438225999))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4260183)) (.fork (leaf 53332287348809) (leaf 53332287332425))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 52233044189211)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725987057755) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (leaf 53332690051161))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 57731273269289) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 57731139051561))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 59930565173323) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 901291679798411096616602468428)) (.fork (leaf 4358509) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438291503)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300533))) (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 68727732002875))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889525345) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 80823031193603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4571527))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 92919001391241))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4424073) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113811198713999) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 114909770817553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101715631349911) (.fork (leaf 119307280490521) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506840682651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (leaf 4407719))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131404458746027) (leaf 131403384938639))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (.fork (leaf 101717107974323) (leaf 4407731))) (.fork (.fork (leaf 134702322573461) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4571573))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (leaf 4407735)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 105015911276699))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747289221) (leaf 121510330736837))) (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4506059) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579089)) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 136905775325399) (leaf 4407767))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4588003) (leaf 131407277777123)) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 141303956250857) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 132507192074449))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4555257) (leaf 139105067229403))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 1204235)) (.fork (leaf 11678081070) (leaf 12214255627))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 16107044875))) (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 112159850332176)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13691412556) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 16107044899) (leaf 16912449571))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 112162266251316))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 112163071557696) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 16107044931) (leaf 16912449603))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (leaf 131955757547606))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (leaf 3285131))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 30938365968) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2433171))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3350675) (leaf 3514515)))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (.fork (leaf 24764596270) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 29327999022))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080307254) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 34159902774)))) (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22483042368) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 30133452864))))) :=
  ⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3285187))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322391116) (leaf 19933003852))) (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 23691100236) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18322686064)) (.fork (leaf 19933298800) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23691395184) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 27449491568) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 18322784380) (leaf 19933397116))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22483533948) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4342031)) (.fork (leaf 9346855575561) (leaf 18143082831885))) (.fork (.fork (leaf 44531361898509) (leaf 79715733987341)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 683387635040142859982382211090)) (.fork (leaf 4342037) (leaf 688339998553290462583100424198))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374825) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96210421866511) (leaf 96214716899367)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 98410250543155) (leaf 31339638579221))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 34638307680295))))) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 35737953558569) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 772530199529286403885239795736)) (.fork (leaf 4276537) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 69826438225999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4260183)) (.fork (leaf 53332287348809) (leaf 53332287332425))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 52233044189211)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725987057755) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 57731273269289) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 57731139051561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 59930565173323) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 901291679798411096616602468428)) (.fork (leaf 4358509) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438291503)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281)))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300533))) (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 68727732002875))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889525345) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 80823031193603))))) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4571527)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 92919001391241))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4424073) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113811198713999) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 114909770817553))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715631349911) (.fork (leaf 119307280490521) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (leaf 4407719))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131404458746027) (leaf 131403384938639))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (.fork (leaf 101717107974323) (leaf 4407731))) (.fork (.fork (leaf 134702322573461) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4571573))))) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (leaf 4407735)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 105015911276699))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747289221) (leaf 121510330736837))) (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4506059) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579089)) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 136905775325399) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4588003) (leaf 131407277777123)) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 141303956250857) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 132507192074449))))) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440087))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4555257) (leaf 139105067229403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 1204235)) (.fork (leaf 11678081070) (leaf 12214255627))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 16107044875))) (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 112159850332176)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13691412556) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 16107044899) (leaf 16912449571)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 112162266251316))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 105565330604086))))) (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 112163071557696) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 16107044931) (leaf 16912449603))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (leaf 131955757547606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (leaf 3285131))))) (.fork (.fork (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 30938365968) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2433171)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3350675) (leaf 3514515)))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (.fork (leaf 24764596270) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 29327999022))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230))))) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342)))))) (.fork (.fork (.fork (.fork (leaf 22080307254) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 34159902774)))) (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22483042368) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 30133452864))))) (.fork (.fork (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3285187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322391116) (leaf 19933003852))) (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 23691100236) (leaf 24764842060))))) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (leaf 30938939478)))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18322686064)) (.fork (leaf 19933298800) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23691395184) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 27449491568) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 18322784380) (leaf 19933397116))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22483533948) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303541414093430067200,43893531317140859200334999466348546,29856974738307892275596510602104836,29856945013238511299420266272559113,2436488464164506157716462047245,244597423605448176702958263867608043539,20771693305280312827445610525757463,2535586541190792238241093783576,22068717640356341833933166460801049,1393950779636204861231138975652322934689827,2070030404437952951942418763818,43974660955555465882030788471492656,43567507215594198805125342282715194,180786690887057399296261342489443831868,180786690887057399296261375476134842430,4536095224758256227553485590591,32886730854116157514563312765433374896712696565827,4496476306026850073976747790404,329669314529127012267222960764056244293,421300193063290698436875800812542326504290280011301950690211926090,334986226631124635566015799560618381387,31583474250073641029708,180781498580256658232740009300354928719,43567269502090665129625028923592785,17525824332698954829484502415052899,196739373710084838569004015051107209316,244597423595527730689204753130610757734,180786691055417244786286724495748370536,3169205089899514502266808701033,334986226631124635566015735788138664042,145237708907,3644650234838908657026756776044,337644439194149424428049649083057311855,3644650234838908665822849798256,337644682622678749505226878858565652598,147387617399,42269670743487100654289191162679417,29856974738307892383682901658996858,149531234427,146314006652,139865002109,29856826167367962444069992996016254,129667797120,146311647361,146312695938,3644632100508856551023087980677,42918648374063510722972253082226823,26854801702185222375792807223038090,304677643984648196863725708,28337441763843861024910,37930991825220477128848,212692057929625910616795628322530791571,329668097554835392535778668967513034900,233962301564954213651349200758264303765,148885462852561673071014973146926157974,6154882267793533346930356730734165266135311712500276596889,2206991148294064896001969964121238533673771585601999573146,162180745131974368052331511499049046175,3169281252668872079474821173408,196739374274607258476056057037340283049,25962752021863400093065534578921644,2416750340277336151345822830765,212692057335377215059369014069516308655,1644360053834124851057981014944967000494260,24016036828635119678110564402598070,20528264717921630841987060077301948,6106099841579108633895795538800789992449832508065968328980,3169205088866370713557492830485,165503815042186733374693632004379283736,209004190203027195483829063202642501465242642108880671530757198105,90986193858357802539151526713162211401121517048104,11927483071150050250929978864832811,23762162893205197033772,1911574080295048211058429301039,3356863884874393258983034162893670121236691435785109016162309136716098,43162096766047774152942870219264331,1030865047275767316288421958022852966178588145781184189941967790837129229844912083229235843536,8444846467282235833608505613916530107756880686821129159174555393127936284197234455030650307187176,8378088713323840640495056609438963450383334440846769992962352789696157989868314216242797393056252,6277808201901991063986970923272492024519684698049341592063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21769439569871894187248817749534717447332082762300081379931730053565531385002583841325822418943365421662820579113734366439972254776377179723907876850602451395087944625589183372833042536015096786281582467563129194610684749219629420164644651024053911730520402012396921726438616071065727452521948656284196357688799282927629497206159714264321236418493424612579706999057903511814673077150606310583118335540558307097309441421903820611607733624427648376680899506749675645704988633057857093027380879958963275061466639939766898318913893030128263603680894093795264495790530474086651693148511683169412162557480072725505541006824896377007036975842844144232548813399357843293572122068771476792772798019752220979969957978070770960340877649127172702948668715711656723890335387883887825175427907322381329060504637311858009911219404246293536296818528465732549903482549892612961457092487772178933565083963917229754399998243547548354350718691731025918920672841256803677844107414505815111522091878825787744428187600384331943870940810393346076203754937912368610436717795554179970686519994192701720405306323050124397271195625991124692584940289835559936811089582975545410316155918119048134291991660798779603252093895267952094789086124711710987570983443197547412789392384854109957046428746117922343030004237267155510443562398766229874205929887228470323365340866477847465302702825110427154009639534793423717139498062374274243651765400853583581743142277431826112243077116382462576492106907844218905222900958676115350178010057085965955655212084191768853713987741771025123460667872844746129526703784512388707456857410359941265064338599280957257175322858244120837990201148059174521860028834202368201553544297170077438866721794171085616753444046686771050734828311957212083123318170821932335216719237648876284410991457438545974969308071572497224291811680044965049524475253254367525707933782551128933295578034410880809766232607710817730618264438061143760423345853391024580356300825435831967412539987172877151451820538201377970032737634520166053790593967859607032261845025804019349235944048080411627539988162175138466070656066840763314557024208118087772477361335952904356321534545246875545935365377513896897342012448293685397922297656161592240339218888001974156414346856121601856021897471849603272441574678768064321570004226302933515078797488995413497628345763176090840509029512217275217762485411409523786803548401038489557093810799777594719610854090738600431265105580279925666760644077183489036415021502627776903567010265106490885864980853069419131660293465010718798350230940026464390657359890001095902046732551785262483820047462257085866741210389989714015432809182666386597813082904253409085365207279187495271240652061628583718505414984291823913082235993442637194030658073043114793772486790847197335854892360199671246933131009547560803337476621623950515479988516066860274084785369570746752932621629783321223649375281547454378917596773426243440774983779255316725029491921804681304673911934959302174519784959320688256111004433541182574334402503893230157343575884445822328785125950066407210796208628702001531664861416156638685270944957253991522713853700576134520757921689636976078359502)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290183,43242750948432238402841872903017142,212690516010896621932307325074059301648,25962722349988821341376621411570451,2911758290802637286683556647703,271179956122054270383555546618413191960,4912455596463784758257670165274,233962301564954213651421275946368668444,148459852573,37321971159045143031472553543996191,289791500822561956476607493682885169952,180786691055418456221277864314603311905,42594189297145527381072347183256355,4912455596463820795857493037865,5618723658712022668421256150386008191950189513136844823430287903038392028060494666263335886636739078183052366178299253548,44542568424457712653901311507501870,41945152189828673927506035142103855,334986226591504507170974256626002563890,94535416946571769040725922489343438375232946106708443145171649919310113052313428961116006955851910510568638072473749732488571999667531911989,204715715923870748239973569215937516343,180789044280418483373714350468254405435,3268289863133308068728265839420,291121134486348403863161126539186869053,5538028350021806774994508676260914070877386207110931588654329798146496789872468378931159469346734770950680392054150894400,24503042583960572545713160042517315,24502874146735860711267074377716548,110356576607101797108096338200095887757124739273543,380176407275923842260080016913644009504578146004177739,180786690877146625427060612515202601804,5497680695676698828281135106149768024632660974130397694535013748173117902075337629486122455564091673182838051571274715982,42837340469862738669863241236419412,43486615319706200879726026239841110,43163305017288257338825382549656407,5527941436435529788316165408946678320034962213890115157575998037507578616395847487235688612047843288394977541867830350682,5568289090780637735029539146009225380571363866903071774963977089953526235489860630901776820692845442011163528929904530267,45434994447018386152554990564086622,138791064415,138790802272,138791981921,138792112994,138793423715,138793685860,41944676733798531495709248820712293,41944914447302065171209562179834726,139867362151,139865527145,42269195287456958222492404841288554,145238496107,145237447532,145239020397,145237840751,145237971824,145238627185,145239806834,145240068979,5457333041331590881567761202135819949804582901085018353878371693254601551684442091598983052056730463718308417930002535284,5457333041331590881567761369087220964096259321117441077147034695727170282981324485820034246919089519566652064509200536437,146312434550,44218049870799285927118155486925687,140938351481,140938875770,140939400059,42593713841115384949275560861864828,142011306877,142012093310,142012289919,142013141888,142014452609,42918232394773811676058716882441090,143087670147,143086883716,143085048709,143084983175,143085179784,143086752649,43242988661935772078342186262139786,144158790539,144159576973,144160101262,144160363407,147384472464,147385389969,147386438546,147387093908,148457952149,148461097878,148459918231,5578376004366914721707882413323461131413787860123888206042308850592444408966481522597247677991736924566866379116225074072,44867086978116139380684467528078233,149531956122,149531693979,150607008668,150606615453,150605435806,5659071313057130615134630054399956266778267586182224164086929957956908378451390204150475290144100287647581999819571434400,42269848960903835281478738002482081,42594367514562262008261894023058338,43243404621879115461828206064210851,43567923175537542188611362084787108,44542112777886345611356556604085157,43893095480028267547037878207058854,45515688248320401180953658309940135,37192095212952838640552,25963197756440607443559670334100393,40242836246231619887554211526120362,4378033287599953340582005454601728500591201450647087014977289419884162361838252209271884509485126383103364315063318057899,37159692081219635016118158491751340,2931508511770125558515583161261,3644646608061341711345616720814,2931520601028285667213412930479,37322020676646271670718814619046832,3169281252668908119266956415921,3169281252668872081673844429746,3763492480381300689683561190323,3644650234838872628229737812916,4912455596463784758257938600885,29856974740725743914825768683082678,3307908780684068547398021354423,3307889435804919377075756274616,3307908778618033211142551573433,3307908780684086572792720855994,2931567749578026538715247285179,2931509719957967308410813944764,3248480404358026903089242706877,3248480404358026903088705835966,2753243933792595895187973280703,5031297842006212819711761978304,3704061686203565761924177793985,215350837716757361802056450171237143490,4912455596463820795851050587075,4912437462133768681051288769476,280485769175762097949789580204547707845,4971874301383395579727426819014,4892646137836059539611007259591,4833208089955706870690890388424,4595504256057592763350442841033,3090043418600422826864724939722,2733473164185317266431576445899,4437086614293820249297305211852,3169281252668908119269104423885,3644650234838908665829293298638,3307908780684086572791647114191,3307908780684086572792722691024,2674006099871630507778622297041,2931567749577900431328611144658,2931567749578026538715785073619,2931567749578026538715784156116,2931567748397308810611199841237,3248480404358026903089244672982,3248461060364195340917863093207,3248480403177309174984658392024,3248480404357900795702069695449,41216362206317068411627154429088730,29856826167367962444069992995918811,24014927634359034497631122274653148,25962603507745050016945417319617501,3644649025913053013600563106782,24015492156778941549673108507726815,40242687689799242252902669551703008,36348613544294680262278551577203681,3307929330356966659838521578466,41216391921713714539212265485669347,2931530272877618485211369182180,29858083935000943687647064321692645,25962752096817538851015082238055398,4549711394572603867728902718383357571207631848,26611551472501989533895802172478441,354244615838900883189965544579389297643,2896650335649181557428597256690425469670380,265862476172014914599450145013847561197,3308021213146746178520291152878,1481023850745019859579198114395175669470191,108163253709872121097190598311940256327146248868849,29856974740727514964384231824331764,1481023850745307100354381416260042961982453,29856974723800339718400574065513463,305740289611161949215212099532488086521,244591987919657472651178308204752180218,40242836246231324307301269732037627,163707363415856724000925370810305104239307542402046,212690516020836410021178806148493480959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8452230454887464728830903576188057936310216169095526223541247449365795497846051169980051147681668455509112329890338025368330551191962252491600911139153258297685396547022474756102413247832688962101178986179855601530026483487739344303150320219197274220507220901754034265339979563715737617238953547954968714526808571824224959277703543812309627472575283517362188779562758736705750516161395515623392313096815972956226953625642263136242295164228372424102962129151794558444434059577867704051141917482195647398703145408634306911481860955959706605658883846804734178240558567480119052971040985389133933672580002372285329436817814096392785581779852522972000670802368911107206881621967351809691395408398820573954495318833626253323021029711993528073457674979177194524242227595975560887326943660784809618257384485186561867129074726230954636604064113611944414880806613285221827161936345154409396988400789535817668314050096481189023200248418053872794887943843545819842030968448680849908748675265543785055056543692550877969817320980896712866444785878557036998734135078643637957001125781456340051794677326891471624359503137446909749504057273645847229384808025252414403984709290442169819989857766518231056576553026761654919159086722005276774295807733763575104614019688844882730501967684378780813438455416214541511079853224885198448286747022202757124364164044948685240198945856731836970087686930855128487988204599660058038946577880573541530033550039967580261300984600091079665530632187171499478046402521243705794798789056474539209051532955413001245599256165003558801250682564428973364410684424250316457623181948468749333583912022967256038657978184048067413394837437876706752517297854550189733125356339552888621178169826886373461922511934206802280167988511088930942698358415362016850890747745672163351518200355492254985041691113713119533904052280379523455248662051869219114867012550023472495435557653422580208908697276958332197021431808196046923820444026998795706154256858364527071900947717374829262067159947355538976635713809650001156093363205138662837140045553572431744345349479772218217561774814439876026146093568900851402984129964640143815076710274319579497885431049562044576157660890804431963596637854778988415199063173836870404394258683317788165629582877233405066134081186041546057016976007967477592133471929741311390316739901505483730510712998397932397274446473720763941606891104325778325011843925577581900047671662363811864422048245647269894212552859075686434297257692604360336617704940907307149865494483255253946567804099379859821777250036990850138266270025538691696158883653669914991323239331961865340750156709841547229940574342575639117561176623495632283370775339813239212601861178083498654036184602017096878717791651872743498158176238076282803000242836936483153417313589481296542467062642539774997550148901907373324651474479061733230522040386718008884214045871624095630435292117283570429505806630086393856521631746761953773630603483566082711989523310119184752115785916394130284726649834411813339126771397250872796011483883641363059486670753639356777767547537600148721705636520854355510725634482576363070140529019352410911029645345684231864275040342451487473184333488068909155151971280345248625959353481749821206307568715312474497366559793163169922456086143003803102098233526329646955806354678371558416371475394259327490941437184817194686048292663108073769351734451108959491668487037192682270667203594707154929961709460375287263909372434701937617311265108353217229504364160213469081999561774896350416766109550935279351812461806957731335520295651486490304731338990124543224217858819889671548444075525070090295213739967863412448363603170451111910322394316279240494128000096245576175974485384)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [212690516020761455292052988652118086656,5527941436736179984164276650442988488879012272159483448959808795158515355573017500932351540239465736770642931936338744323,285799435537612702230394078295844393989,28559851377696583346971692378362890,204715715923870747649659740058528388111,41216391921715633288841700593538066,37159860451945310204367207345001492,27098388731365070240011506680108053,233962301564954213651331188558778078230,212690516010896621932289288684243522583,4728248039213607473803321072649480717419746331,265862476172013705378482625205320029212,253903155390880393044860577660962051101,180786690887019922300633359198328099871,5031294214637899650934769095715,1644360053834124851057981014944960557257764,269408099156990343750078204944663368059641247310124069,353595011675925481313622101479824364585,41216391921715633288755936536466474,2931567749430452586125570872364,36348613544294680244259755021210671,2901980534962489597410538748409165874566194,1742442458414731581779862038066639269794875,233962301257902770029004739477326795836,108163253709872121097190618865302575331717933470781,2931530272730134617810258924608,337644682622688423272516633379289797699,180786690877146625427060645501893612612,27098388734991847698855393933857862,4912455596463820727671933408330,2931567750906282192812317611083,3248480403915305045320213468237,334986226591469448026535107444248155214,1742442458415276285070030045950112242635859,348928272010818129802198241841128772694,110356576607101798487359663146360226311469650941018,41964343434077515671559410883274785456876090745899158254309677809013167196,40242836246231324307301269463536733,334986226591506929154738201590283113566,30830520495764334128664042811561056,334985983202585639082281626363433325665,334985658654310537019091836544430642276,40242806545342526317202417183528038,3248480404358008888690196354153,22150193853620193253043289729537133,2814859607345103689718300023759741516878958,39593640672917150180254835660723312,99064255601,2703965711783543760327469995125,397739251164516792961963128,2814859607507293618933214021940750292456572,271182714529760371142857923549102609534,446096283949101959950210177,4446986516095200161182382462083,311059148814575586827084950650304992389,26611551472501694385977413647635591,1030085803425866628615685379210,11683460271360928952060639893886093,24015403025094932410672598896252047,3258562849383394123482277647506,233962301535207383458027994200604152979,52093929536524157818007,5457514044748512489852279344008911459990878272547975759693761133559877274896864527851026053102020591575373725818767381656,5538028350021806774994508676260914070877386207110931683020726155739298557244563273956403942323297769682089509615703266458,5457333041331590881567761202135819949804582901085018448244768050847403319056536986624227525033293462449717535491554907292,18198763908528512699615575929761699992221521053,19148843016445345784024781799429280,86177518753,233962301257902770029004739477327877283,234617179610039283159018800368784086184,334986226591506924726925142144591860906,271182714529756741413920027870466151595,690804603644669264542801520312494661471956492122560504631136275680330697035045681478911535770936618480943412138841261,354245183993966258135752028319805183151,2814898825899734948486219871193763530478768,29856974723800044570495402229896369,334986226591504507170451836862151267506,28559851264039846780347651235779764,233962301555014424824607943530302182583,289791500574969112473386983034631886009,446104400660633770826765498,343615741612568149783125404800753407164,289791500535351403996074101564446774462,45284896247279860025886027030091209173060256193951830140106116212898717017923573766230804810130028211264426207887555781825728,79197344961,29856974740725743914823576639247555,7258713083013303670230472422430194903333420135508447859910,180791640716103037802978328794078909640,26611551483382321910427464744834249,74707103424301795180449636197802458462765989439011209731920967743767344694327557694397880672041007883817087767756,233962301564917944400877120798183134413,3971604240612295381216374363343,34238985495088146722386423364818128,6794624082069071378419202163056156108775752598103596330679243893380309,829421885018197189747054954505766033410058286035124218786111821014,615378959296248039395661017,337644682622696886934710375181049500890,362234832558000212017263669949102101724,3307889435804919377075757356254,285803329829580036330057194135986017504,334986226591504509679803576414528869601,334986226631124635565997741180838483172,25962752096817538850997489246409958,24015403000916416018380011912565991,3169205089899388377286107469033,1481004571665327661550539078021034925102314,329668746621658110463587248389175547117,24016086405474498940258565040116975,24015403015424706445376282910921970,4437078158896686718790319641847,291121134486348403863161152928271242489,25962752021862366931282223063635196,212690516020836410021160769758677701885,1377018814961397298710094143134070100016189727008232702,679722789401933317264348040284329695144447864247384056776397687915399886672024928477631038639088850322085738256110848,27098388727737259745465289083917570,196739779833647096794409754901029819652,24015095995414188626730668753360136,252563705030939839788697532302248219913,353584951561122601090581810463697343755,25963197680277837977869680838186253,289792230989307687936742755783931467022,40242836246231619959664587495085327,350936555684355638941192705867319153937,27098557110553226165562959485932819,40891843652658051298895665718629654,3169280052597579692217973642521,29856974740725743986942745207379226,36348613611995264102518327780742427,41216391921714895004714603023602974,24014927634359919941346655232824608,180789044280397931634582743388680099106,212690516020836410021178788556307436835,906806952303608306538243206965170363520322294689504256650758926655680609503264996649582132306398638849492899713116586029848666634365695517209761534403777831,35537247862103076625400500556862761,180786690887050145888953636101090940205,37321971167507476194809173950993711,271182714549567412066571908728794912049,3049095516376232303599166139747339716334899,11280538133259982205459231384879482356524236259778277807412,3307908780684068547398826661174,334986226631124637632033121417578681656,351586159847331051444157930458828608826,25962742176372263003291684005385531,227315350279731086245170045999448266046,212686864563100137711684613937781183807,354245183993957793293813470082250151233,180786691055417244786286724494137726274,359053624936848659371365701,233962301564917944991317048532981880136,2703702151933648721566110946633,4912455596463262281318677255498,24015403004542750683273349849847115,2703962104782417766923493152077,162184233775764140360870569237741704527,233962301555033768375573541551139198302,29856964820279139865504664390112661,2931567749135250637747737105876,135591560153368448936704473536931567063,29857420400348812579478538015905240,148890087241915037139413431297401427419,26367786158194048610117759833052636,22068687851210498055109441380160990,334985658654325046490164494525854914016,233962301564954213651187057966533350881,334986226591490000208748862462601467362,24015403025095965428340726094665188,23853846944154740722340333189535206,180786691055409991231495137509729637863,233962301555048275485498986883753481704,36348613544294975482225928046417385,28559851261621995177147189905331691,26286993318060046896767398479762924,981873342138933371907235151074264588857644951395210733,289791500822568000662839593871653606894,40242836246230734389795478748698095,40891873363221060489669272447751665,24015403025095670316473141196264947,568963797815901823857101530085272162013425701738283031930595907418177987441392784260036082005566879274485,2945652335774967075503301733290441324959222,20991059131033637452460723718392019643917770652618087168917649283535862794102043070318158361942204962792105399046542507218431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 44529344652024959124890399198594835175140069424132669908139448286290468773335176045060058203680160386680976994040005176582112671431185339920219089043233698932675860162966099185912326300862075402073448208283014418449720622208460239179380446488248345737082107901911658944151414176804500676272783804234664463908267456667101234589361253582282413984847741667345094197598615944970839879953690824805159115987910364232679037611010311478546877806311166136857033777072315949669118269679031245389317739267982069101464625831144112067811244570060511142242517597950866943237592462438908952661364990840601896966084409928236730204838356134174948282675584011190748425753665335183781180830480804232815786150188190151647771422596613617131236303603037032540859178087268591757638612992006833780390113873936843669378530547176442183905529648332703136882965964505413504619182303549168371039974778227729950938546953635180377476317978100031294133331219775801521653707738448644033009299352716309851347736200450219729074125311540120704801894453474952205737099869531753205079686406567234254541060854614574650770022547761468375154762216420038773193161548016751731440779737964489383869143027652385638978827557682806964933361053030133186504758524423006654877300318776901330984233665861456603953842698456033536639343279237978493186451616892606067747660169942668567461196722920092694262571671640057198420781318897050530390415847314703163624115789049952569384957800258216225023369143917082048994162954673136498530599343418120454745105660927121724189202197696753845124325343125638070175359383687069024537481039197679410799617130628792043774492166251997722003611816113742093598419256597629133884147137277116068332187002645132409102548774454787588392711036872823229787381840545264529301165596896797146605771884215058982800053563370991484305364758731489279354625291883480199505232667121668010883333444723048473461375040534191817203887310004951826240252300258620276059452636686623206934717662726981620553662730763831470734692806241951153313744594037980529306605144710726335465257651704053578642095774838109548573738826139163513628808186344755733918763662373286530141513532422697494211471284872609602184879893202954394986526902358270133938724329394669098415150704620675010940941389919552362706603278798990274441276909730148386009754719112879312947303783042039550122531719393178813019588518596136485970732538349226958250181331307357803444468436282897857100576957605144284011561727268152652975163638003804631189472013387415231493944669689286870439598024225390812374191715668296898198088395356312746797714577794384714258954259973046549896882897074829595510770718626440648266646039665389926985728633118973922850988432408194956028515993376884361481574709737629301130241388624654725193443067084901579042607982570965835990049372330010200558612102208487296410119921957610384011924231729837502199734415385731967909764945029327341506004845436830134796498457442749611671558230123538656853786417076907758705508220772227491430258244943584359833598907822941546221320189662271301530253056565059540260300110995967757386536825662097987262304065163967569192918981282237278959335863407203013670900636713786570884727146774115744534745660398796782226119279403301654298512995959480124258469130731364201127649068727944039700019713721233402025707795455606080324584343016638737547678290270783556576660175196989616301908400589089744717716432233566575813183592263901904288823382623848821549049710360839066092077501793494853959984716537066972939769454212515681097705326998469824894347018079886035875531563592424971819616977564881232866268987347110277069214567402774226976351539376593059221010389126080956160999506456032095802773194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226631124635566015729183552706136,29856974723800044570442618959861411,69453588600573953107556339119528603864003091673017407574856000844178316213177002134525604591814416139,289792230989302851790598324310127548172,271179956122054274515680266722927712013,25962603507745050016945417319388942,3169243775968373949579543353106,24015403025097441311990608369850131,119857585710319015125355296985217002404918193133332,24015492156780269859370401106794261,3169277630613869768457377847064,30994037522090575153807239197202202,4912447133983083493446827644700,29856964820279139541230102888584989,28559851227771334232054041977853728,35537218121317955232211248051066658,25962128094038380849515685307488035,5568289090780637735029539146009228862623316903914570193123769797473084728862696869472640366582804473032853964599196751662,218001829662727834746766376423557011249,25077355767040749266763210420548613245813032116071208615577605890975807800799650976133275129702540732461027214318140268340020850425173812,850780496270947030184693008998123726528879874283497432058440030006,200727545010051708318298544116743771959,3061330624048253376424473642640382040379092161572963962967443130763984369257477232454530200946237956376030020292468637336276222187324,233962301564954213651421278147269629757,5568289091081287930879837738399539090553578689825798078502214517101581273157456048744208698351255160125249959766345750337,5449921675937105333832868654586789346435513673693534832006607515800671934709284549645598828309489384113149826,4536115777825355249546074101635,54455112777958980425604,9119519460974340231988480981021422493712200357744992881368128081655065407655658392880195539680068059080529797,37159692092101738334143883918808966,484814970777868088527394695,1426203646406363384273394833288,23853123972658047252902510973785993,21905457970150020451226353882208138,36835133924360283479665662222243723,4912437462133696564074226685837,3644649027684030461684249827214,4437086614293694133112160032655,24016086405474351366305971874011024,3169281252668745956693143197585,2931508511770089520916028692370,23853846944154740722340325673244563,3169280050826692261144004302740,3644649025913052998207131883413,25962752096817538851015081432749974,5199430377267353556949168986007,5268822730530457156592939177880,5358043881839388128300522248089,5556114288125048972284382123930,5437269626206829298261298419611,5159816296010221388152397010844,5318272621038750063339484911517,5278658539781617894542712936350,22068687852418981315028874801878943,28559851227771334232054041976772512,40891843652658051298917663467378593,28559851261621995051026607250610082,3248480405686318590380841637795,22150193853620045643061903034161060,28559851265248772509870494774728613,29856974740725743968868964479965094,28559851264042208053658877703493543,24015403025097441167866622859057064,180786690887050145741343654714395563946,22068687872975737888951016173574059,1377018814961397311337922372282001047773227418799970220,1377018815095212671564847581162046185396555404418619309,14274088619335996136739946431877354068587583406,373681720600139338772940790959426958051518084348309168451690721165645171415886177076330958458507872458699362430389632060727859120,32886730854124797821054468377034102546341315057585,41964343434077515671559410883274785456875522759202093493273469692433209267,48552154674371923908532,330041766593454182076880821,26773830569670458128924066040616886,4728297049179121278206568344148675895746467767,6669938462343471475432667843990904493600036108279608350648,180786690877115193060098319421263845305,135576197050,2814891513766544372462291346828105603946437,108524213413721982187621044777635611778373124200397,44645758369276766894758860018374830101269333289523461386875126908945770622879838231551301015343013750674561275857,25962752096817538832985289760184275,889048991724709349664006518457084469592475979370534882,44645758369276766894758860018617960151402167913492512253011879753291457529600348490775192658436320290899247601641,44542112798441774127815972010235883,5449921675937105333832868654586771252596354161318781907577530140876601032046155801580553898127610756716402674,22897371975842898861512893692100173391439618322429438330043193851275036503144825954741532054764261177922467982130247343616016978492364799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 940248429278640211686830641285975689784684715555291709138163399548548073886610045799713229390567977271357432780012598668712929633021431826646842765969116673433380581555336006325459091250815703484248930875118624543146808925025149772927010650362387252169430437929143743450324517071651531935028927592575253425893142169331714156563673346771758888949679807101686343187929627410026487044594371080550198044179300663538830836485940353565796095301942793792528670918304880714155556456384735882291609164701034733018349337796536276050605554134301112310685289855859448164134275006029842509599085032831229236072154656028330739977977924571251155807399452911652821932024152256207256702447642106641578394458031992368542473344308788080782193651443934842539857804593778532925501265093997107062302346092032867915017140608426608896172656346070985209627118974651697030013905713511419111852953035176794803220437443615529666959183382642820316732092868395608688457859824486037289231107078677057730597262695699951032084510130212444489653604163450762846786881626614737266910669098600017474724825340798208905898559340875123155607616566264688634236313337968623405477386720136168715746356593803077318185014806824119274231132378446311545667632352267240176810606137864772425507429924672103949705918051993072885344508857604997830065589168795031121309425034226042268765613318026264100585346829713059012268169141094963270628655613265252466933924458867902226308759752041688319598384379360680745062198625194163000050833752373412157839450127887976121729815166959306350212882695350842847280173787034176919414664768713865077831163746507599006292534738360472873541523395136872148854909441254557385510771025719395342019125602214578223183407665212808198839197126071188157307888936861196214188073139035609206342313437803030799816257757107126611484992969896993058231242767904335431676351385044759531022232871951349481895763947856290982850334625066918666545401128506721149843475339921805076882421742980915634789011271077016718832690634443817994360125974836590808447500166334049094962567548397533655529548702108530617782860000471273304797060449773745057110125903984370111768059330769361466344877041556797456318970933471232602939022458969997615522838971093982002664784485861994490366128550831502731020448521629779335497762349614692400763616447082474517028834437862210325003231595542713871403036819065900443814552380638107285867965094481224433413191326794596524132543564340849072321044011141980991849612047970419638497539094255567384543302782861018101461100376616241187625237795443095387751087177446412128062181076319862669495977071509834810594695257910178507563580183389780203052709138113173927037223199922840946904349698571223637934682797971234513084422172792647750934581966035907778468434180728739911494713856745559242394650957292061197565487707510114553784723372609454673418572253086812846189213738092556507173274022125714446042672710750365021463588633221576416289516661118648092699281047579620313035555236542555032503757889053789227362693084507611631357532190933623309947754288451325241122128963194547076724048272311873190731318846870726129134763684100407719184768810271195091759476287962253393322241773243571520553558)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169280043742926342063968491548,29856964820279139541230102888486941,135573313566,24989711405600417246976269611571233,665273642082166178446395099436861725170453388832859119577335222198751131041047546736184671140173335074850,388070205934956382462777381,374179864719714405113499479396003912833749541619603495,27098557094836157474879251874781225,27098557094836009810795287969994794,4650382417505812843564234595530298123379233349734273266826920286168142173913244612253868489793427294652777775845309782069,568964344695422245558207408334417306324482142102159296952249723819486706956620797568194379383511661516854,38095932764207618814478210079990542824599170206874209883362375027852175282427972423420155419624491481282340823528819455531071,364893450808846872976452720832508139608,63583038065827956744964787890786264568128191338594,244591987919674398055284646012853327973,1481023850745346749501718801246537436633318,8458991859569199636644564563174421454762789639217818058785613877603259881030571705574592797198580989154138354,2703749302401941072917420939509,23059569502703561583224357057891538744301951223,76360514105272758267020817682215853134344916784631878091325623142929790185239143199422795935437177565824086546680,8458991859569199636644564563174421454762789617825455246499107733398713059322517008547035552248653546067695865,8458991859569199636644564563174421454762789640864527917731702495911631619342174768156030196384351861352798465,205442420519380721139090284486208670100936050286172331254792875522848573387824581314179050974525903629304531931164982832024853215959129889026,10385623761770341198625959405951237,1644360053834293267727412465343777556863240,9991675835614252638611677436961386096025934093,4650379954429431947300286527711896894202814088632600368105301415066027870366348888266285294098073401054464807884279617824,69296061313590883423392272901524860557416772549227775687420626601863841972233818365308261475181064087003098880387,244591987919657472651088220817162934691,4650379954429431974178043953248670098747214546418297407444311166192594072364827739885529389776488997990335873986089556467,568963797815901823857101300324817105057960812710602409604351390431033374013377295062874011099725756996084,334986226631124635565961692585094027765,81851808445351957615566291149282420204315085904376,516954557833967856458207866802490873218637643422875142790015647192248781541498065858135857451546487007427537108280862989530698973927101405765215460726036184290469976575]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28500553551586672911242324604711731005743143504065780250466527021183521367805627519847446115417210278364485208198743460594426014992074193589701040903181867468205473779474162962976173721985135793118972780195103525255661116260872981534318568334459115943981291654007595556856046059921711023976122000980344550380373231730055384431391525491531728923880337267859549806836918606283617164057487929147201531237181041723084441241895204714642178410765042408635289062107485771626711209687446818512882560147650165716849963798738961399493686346225980181859948957598243930239365099174525404320046923634111403410927297282778352715502066190549488597023327401044647388075312158018292251849126035306190292296936040634433570721709020906233318930884820298434688671559554875838416711688371838012018388925486943232100663703359430719048927152375620899257976551938727117332117425077029505975570544467105952788842002424651086182846469978125571134245365014510757965438524586128323873836578105357623110026331988368038282714722541665541631365981706752457897198135895500191266844004471216077416734541735831798882849386195227902144284473901387120483922795211002702864852550086381328442489339723732544026726324400356537896402959275039008723741120783572891965218299520091205874359610863049496990200716185932220000035731218888358119164751947861557336069702287636826152861799592122601336645030977141496862924156098392437238994928933567746661566260680249358200897743410305712544193612857755565617558912309303480730732727190803757812208211582313551781081876315954838478228024401951331269041428868521474478198068455786400230024010619542587700730993882428465264368926031813769300426957549529844551916031938249668447717915662992422390880907723927517069870531541079034716979781867670296102074198895018831536364797742217000589610661966960933204157728729087000664415440135154496222288865005260805913713086533974284671099876664723219748699830631350563401059046027323965242062519133712220208393849423666853524971126863332274345183787603369857382162779603010324422742890993906290043937669683813394813805088286675631299183063796405401034379301135622730015298470917461379316336089007596864840974319881724298426839450371596916945697012743744084846194342966640776921769855422373642961770279619704388406123765106485797243896850617917135909980554564350706323651210969676749757815887196499485848493881215274058353106182105366213657384931204791035906747430929846716884689214512678541414369171605648370185290102345296293368153373312447975547451897482685076363821379297076075416743883224341831113092154592466655977244177703469204783568903897829179550957034624070939654512697370708621270808464638946796917596245425028212706487403571815180944328365455727779453658522682050601972855384434587207855957802377190876237123009035563883547230665844596361001750520342344404666123003454073590091349655071161240192627539121507149633449921394680032580455321923416975494718787257577049764373660374147419660)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [212690516020814649356227553649929001559,40242806545342526425350395924060760,212690516020814654078954333288272796249,568963797815901823857101478192322344536257777627389921714119102307935313942663194692794138694577788394078,4660951431708335000429170393640725429350824097396993295008774182624624385517740739963453275050453049603627649,568963797815958867330491034895229520689258452525492461401334104778455244264482383113636464851093540674178,568964344695422250531621919873011023543412844449761524522387265261962075244366219489058501304904296012419,4660951431708335000429170393640694670751904253566178157172353048711170587708387922530654519560110466345835140,568963797815901823857101300324817105057954229085435080521192495012341052270194761597208482997479527258759,9321347339728346045431934325856712102500115375409593368875657476685797749546646905667790145959381543017355915,610769579226742025982265908047778321007284887898392357176363021592893611722822427324822451157445310581862612057823884,38674336559377374348289406599278152006071519260562754765669710795529218261497501958626396049602219748510484567823219813358221,22478465324016283362044947534593791176062306586701399552307862139955712067699224070573226395783556118922927189767433683573390,8238815992981032291951626863274127066444136700522164678471515544495170152032882076258741388891402218963573391,625545331550394435723434607713428101936022467438071618941050680843107878861388676371000592254634222242039688138431121,610769579226742025982265863231494204102467575781234032599880532202496229613316752206031173820498568384371399799708306,337644682622688423272246417401647569562,13202983128245516506623520665225158532456880796,297767842749079285079984109965093411485,5538028350021806774994508676175354083901457234553752801338055836684542229139329756766960958456376193914823451657489193630,350924061353539424318362089001740212896,24015403004543193477223899436587682,116933333969616434252208668891460359412122296523427,271179956122054274811332581657615800998,960911027232220818239393647272359377425656651473590954,343610791872621556206735088097146542764,5003424393025470676846722118478615388106379820067649761923575185446809330073871736437252679112912480544293793429043911363,29856974723800044570458016686971588,233962301564954213651421284744609405637,244588336937369965121498335066463705798,26773998929515800940641452321512135,2836646320513669412425570823782266377968328,42594090240179210680047847661017801,180786690877116401986188154424785017550,334986226591506929302600382357087984346,670530014115197424354430248355126553001382871613119212,334986226591504511303081021705903938288,24015403003334267657609265698478867,101247788222589927490035047334935830264785653693106221386996667,2814900152450046574232880324222248418614204,40242766921588976751985115715247038,40891873363220765341770689896258496,40242766921588977184368063338159041,1481023850745019897055898432343699773168578,3169280052597579674625787304900,27099032460184465602060925615184844,312791155741108742486530277079102142995547268327931685272326114011726019089250126286331075929330803962549106940943310,312791155741108742486530277079101778745129976003730887873218584601931023637967804010170841214503977917995630964349903,4660951431708335000429170393588819814773586598016418355888460865992905634578180949840977521924565384267144144,38182514128553313291812774482191344446999392517874056422417523580023021356013362085943657945715714378963024452561,37848016598389563452831280074453739647780625493214877424727085978659318635154424431568332071719413363490480437706533065825234,37848016598389563507879726347699811534861441865026100892400889009692534903926356555056408681585409079061687467336092757367763,1486468365370321746775119793369729260952532,16458891953818143569227199245614054489710500827,625545331550394435723434538452712694020648313788438035615577163094775132846348504370177363580093426597892994375982044,38182514128550852534606704997173089381037095151633001901614191003716663526211977868751042875561033250036376509407,2373971310124390039708249346692825772104672,40288013329350044785633,12132547385307178685761299984929150615064681443,625545331550394435723434538452712694020648313788438035615577163094775132846348504370177363580093426597892994375982052,44715231907040337173477,503645074211795488284476079836812495897827730919173913982388251811769828848694686735002187148133421642776117394906087,89936665579,904032306555553959090758058844574930838964656335494124,134831242885678234715287371766528706132179909975027,850780496270947030184693009000118460968403774504092543313112046582,3773394791769710010273758747639,27098557114181036642074975015214072,674797538664084470723178302056028078973195297419188429373415344434377306453805939264142771835627128445750375415389177,134470283181828375572295121454336536024563126410237,10740632774292898974253094747830360768736470228404818877438,2836678226773098446245709926353118872804351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 778867170805550285466710323355457740033723934488653538691388676808011360930653480926427600059672856802801880680039688228772584687149166611282710536710526183789273179340209709040279600314794538914322205886150648205331797298396700525701407666533517813544126718374865212862675921975545600846714468709434102098438689943475069536978846881212761541404695335683185910037318976597413413276214616522952987028187923532130446562479736605533353434947718233024723563260114808287662061386137645568552872834333729715860202336199462956098088312306850216284566229459325914650200807937618906550953874355366750902349421706182971269841530041634830493690555931260891075051718939939366722852507937437643559470510600905345113552242155983274611069077468043496453893757473539185246595531599969868326158558179373007859307592629535965470832176950072190411759800357293255377909237065990265618954620861653161615824050527555430902852612283625429881627766757800760486045505968402365494196318292021555757290020948447211723849132798819277195434991505321691548876643176387176124145945209332947098625414680274597105645528622956715503883591602111139468314298256107568075374012307973040789500357885804241021390483725614830152409618105213598368593977335793980533776927037798916844944446278653533462594362168169300801905461233946498280207293171356375209195767883616733385509886033987550831742267476524518602939108020383318334761282452265267395214974608971560249191757954122514169621439904163035101660853245483407808310060344842772080123295105544167026509671031470409946866048026336860995188030826885557061265426149973415013272343157712405797969336919786254138692882583594874523561036139703415370786235023268236130769560585395498502452260722785745314163629836953303244037491672829419966482984297782945746968791289743786547462268195293734691957865750856349275566452162269593892499556211168735748169833795756213362650877944698081845686994645342857744217298888701686559441922768101157088533909898068535157800225858669283972611795425452970741684562987260717539873683391227307734617184034266981512060685931532803203054403402357929338127407789755215198699967125363087533113995931276390610219914366120052681720108155612338185110242157646424126291838356066008932832594152639272616857913135326955898014652521305261210277879870363259102249093403057954044234626188032813320977582108455262861977541963722515397460250002702223266175807523224536520244800912942346986150199258622773462024030785511524438587548074972431545552388509374892680644283454275047558007174349482867404351778844616787086689407617631951900901607462243983515952796354264949643277527655887183785044308281746779436246627811721673244928501754205347789621508434074559070040402273248978024349670294240431671852998664697535013667024705835311198172664519860249675071197834930202915753655254442608214632941849866906034962329812992091505190427487038065021848628116123773006418751190198422204206290199551837437559250609892897687591221720126574705810861976409469135912143367408105460105701719873714974483559431371159746346939650683897518119212428541475681810123244222521407992276368842209184459486584397766576798636114659702103277001376404620302822966943409183323326835646772087289283512)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3179183572912907672899575454723,29938094473203659080596152629402637,665273642015408424488667913639902757377648480473226371665564369527167444719292709290724726699104577625104,47371563053654512606225,46028584212168889699706930931409067016479576167245743209598974538527074997022651452828385816642774285820695658501235095477266,2341300877963998888197227455792690379529235,117293223019939310667490138593108784160215018871828,981873343343195391365202683247532067674426118112386078,6694332663857071233732945315622353086419219979769395387429,2550371931711898486229430370194451577074126360962100468777,960902258222614629489396856794640301671396597836127279,877118411683607419385992169095189061104055598009443464970898611255,180786690877116401986188172019386981433,76360514105272758267020817682215853128012536904466148654099084900267170224513440913020577589529340940391337270339,3307929332865723853856846683206,330047521977629370054974541,2416733410593332912086616513615,446099678294150901181553744,610769579226742025982265883603346604993451852677044096263825088975272887731587419691137058904869713421822137857055825,2009142084206316353665429595411869469875282,40891873363216485354799449295821907,29856974723800044444341828588969044,81851808363671560590140411176162909290930966699093,16458891953818143886143477998843836195359792214,14318020414761881342623731065165554527955426392,16414829489969284127477427242859373195942206555,4549891071638355204385110300131858758770990172,7504896435317329887814463070728753287391418587268968503445937206099796968450796306562231579450046833389313119,16458891953820091007365321505732923084446473312,234620424716309014562779574406723247201,2009142084206554078047524597867788462300258,4549891071638355204385111628441567045143862371,2693853037561523490920436505700,11419359161535729140109969975728502133705284710,348930787247542048227791371861170953319,426761587546799704031468649,271844407573464186166708255270979116142,388070943804739122054143087,8032388858218151860399957738626161,1571507407818058105085891785430910094468606998528302196,36429148956981105958248067685850230,612000591251880306118243419732397739726978985484285465374248833901263334395433870669286838069241930327006797382130808,194757403643077101867310871854712102150582258801785,348932491227475346269392866984326143099,20892646864586795759316194190902671780450075600534528195665023,626776343575528235822848059759507139146846665631078852098615735701121742565650098409357014089551576506698042701880449,27098388731364037204317985048861826,196734181541972067974628985725641661571,24015393153007870083274670648597637,334986226591504507170974276417211866246,2727403084962364701915673881366354912489885886415628907795750871248656306146483348,334986226631124637632339300220736904341,568963797815901823857101307746366987206818113729067386172437280637138208388463046936988825269296989052136,3169243775968500065764688534762,25962742157029449853411226125114605,3169243775968500050368572726512,1481023850745019897056193814469047514045683,45367528243378641100755015075929408069622255034341180087597302249789622564819288043865358660535178290397276204214188574350581,24015403004543045903271312713063670,356243407552692432836389369606797597944,25513157709174282682218376104739414928141933905928956340706556,25962742157029449979536206826609918,8190643958062047284141995540730335477333029005323231403289,50021832080982629147408420053904309175883238946146269719207200,555406624712464991541471901739480915221796,3050580465614672569824460447015,28559851264043978941098753941577001,233962301555014424086594065402703125802,25962742157029449853411226125376811,244591987919674398055284643812219460908,244591987771101040273813874835413441839,312791155741119943670998372173121514658898989611943541456480210533691352293691912347971032278569502662940307407084849,3307929331389984325761059298621,20991069220411051717308348638570855141901198215427033044608094959736356818249026526655856118783265167123382226599130416913750,334985658515640700436933500730859068760,92085710267900554552215074307901727699781731491163,24015016766041863045010915011599802,227993175263276427291848964312583713963842184802170486229486894002134596984270,38182532481025284979168248182125398785352677396248881240633368206420198319324479928705729287057072132514983812607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 346299200941619570195688816716909120422468722008972975443023385635706399077479985421916940660707255622549295347306019958234076288025575462941257176606986599804786481778825159643688811591410922480531089581487244978283331285458227442565315094057656268484707725650817556624651921559494635042328142152865814178098162846317137630411876476766238672625698929714893050978933407693017465388766097728765352604441459963425046414520569890419886762526214277953710020900400568275720061783445472990223349767833416175090071999072315085603758355903256088826968065618522540454906884332383126761228617114088672776566792947970388125845153679477352809381978176868050788760644715580420804218182338494496157595080169681015753539844750785093333526326055295020852959372981679191723965558520678451846084105464001847048661709327251766037348517230030539511906615655733485967919766760224874358130712961344763689584670395676261697939226412805880011671568570599842132814815915689427970430700069435709287442313653297580914722255962972775810806981347000665930242553108166268960863739421254697536132038322064186027425900158169076878142339524825599837508637470498104278811979071410722318197633121750997255626695072279426526607647605764659491565661144775474275393693824710278653835625971268842218686673442222816262000864468333726387809546492483266288649555721206300135215997653105369761155303528488275648100343779259835459654708525946000105760373971042982541033550809493157627848202725941617087152408492983480401358902250497325134985316582616578326190718213125743077376668127865377474023014662793671088135948009764057315698172412452534384141456231451358096567846241643216660201760230473489151284312575258802497514092078555069179143758292042049790372627146966570857911971903579607534587444042118940115665605533534404285841550720618593966575720663652100825400858449230659717259385588121010609440868974667379666894476685153938400167344276989378511668907408968071083758994419219782726125086840286494009995494285762591147720606706198816440808701930797539098011714042101387795331576684748926475394811460758451773438251607804424305113179091488520337537364211711082335922617022764670123796453449386128962308427562918285304286805496706500630971675775419050396644438538455588706699942801067426072301203687879869372921367050408313702262057723176318694423072115156258000592594585437701677094855209367292160930571348943067123931493246284978004409385825880295231331493450259951725870150496749282401435686513411712454181348201390143386895947273471990756650285345924111154388640409763716849646143020417584509933876810599297922926102835056161525647862370905791365566443243914278375460116326423811985474432168510646438626818506478917277474585076331702309155589505483594452312094044205075185095020252681544716016178792823745264921365460187176435870843746592922417544323183163502196470470249404751327253523933313400375568401797493172337713078453302535792559119163964503139091040432054955182138890880483244324040971765253050828530751255459872596994849304444117408145554729610927540651546732810858391590987691786234207352156147717882415595218790023319217751859216918875362638626213933902742364359597142939374564267377613064840341560335784131143673779100762568261992)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [244591987919674398055266631612733234689,26611551472500956498200073198607925,334986226591503298392764623382986366518,40891804034950016671849786357063224,29856964820279139865489271227326013,29856964820278106415418404123221584,568964071289081647681716802449902874013076385799778718361755731743072791770295988795366188610131215883984,29856964820278696837386727805329106,343615579333458902830439810956124036819,941986671073048572063879070445656477572824,244591987919657471765212089342911487705,1486422505706690100470352123051400514084571,2814902813746090523622507485805807757532895,2341300877963998888197227509835885907975904,202841655270497524387394822939247718868242133412509075050135523434918347612204384079986577625685841611672797685995356810299211224418690899682,40242766921589124326005875112582884,335650272325325161249754670294062866150,38633489352895717267326606026384537549846599456913494862622379209078384620772365199864088964936500445134104665832,184770561632823630474783437441361714921,334986226631124635565997719190605930218,312791155741088583963264340768532946355870581699467798649835908663655885687742682836144855582411431299994233153363691,312791155741088583963264340768532946355870581699467798648831523292258816438394052395335823925171890399927136120053484,38182514128550852534578166597721306928206858117610815264872547444293931358367026713366873419123321330098791096045,312791155741088583963264340768532946355870581699467798649835908663655885687742677518989443909796085048665940720459502,38182514128550852534578166597721306928206858117610815264749941808137062553514234765710129060862070104053375934191,38182514128550852534578166597721306928206858117610815264749941808137062553520880905669241763452022738670663606001,204451227295577830261675048466432870520443546171095083227044087741346576651703048580073372087380419458686878082932036662789775090,38182514128550852534578166597721306928206858117610815264872547444293931358367027443612852149243721246079109406455,24957425206979715608114629939750106264702581319713755276738780241863595782678594797372237803067397640800741077184214097567480,312791155741088583963264340768532946355870581699467798649835908663655885687742682171530857689953494848090703013191417,38182514128550852534578166597721306928206858117610815264872547444293931358367026064329766102269867763785944637178,312791155741088583963264340768532946355870581699467798649835908663655885687742688818319873721850008130746876287885051,38182514128550852534578166597721306928206858117610815264749941808137062553514234765690317182464028093096944312061,38182514128550852534578166597721306928206858117610815264872547444293931358367026469977958173679926735450732076798,38182514128550852534578166597721306928206858117610815264872547444293931358367026632237235004221491729132849045247,26444801136757774955756439382790417415032734610376530811592491266740004318468007821114372082570593784185992064688671451881216,38182514128550852534578166597721306928206858117610815265093226802178619353970629415522496671684819679675964038913,38182514128550852534578166597721306928206858117610815264872547444293931358367027443612852149243721246081525325570,312791155741088583963264340768532946355870581699467798649835908663655885687742682836144855582410103098392128241377027,38182514128550852534578166597721306928206858117610815264872547444293931358367026469997770052077842658811736858372,312791155741088583963264340768532946355870581699467798649835908663655885687742691476694765368664235943958709866176261,312791155741088583963264340768532946355870581699467798649635041408123511903299937574602210257096155925771384048951047,312791155741088583963264340768532946355870581699467798648831523292258816438443057708632723205653419461126284030091016,4660951431707867741037373852260901724634626235059913972747795630876106268740341907430327363702639494466477839,40242806545342526425341584798555920,4660951431707867741037375066636475073774862274046549954831587663248049919563518095953855207336138023207280404,38182514128550852534578166597721306928206858117610815264872547444293931358367026470007673572392125701010929852182,312791155741088583963264340768532946355870581699467798649836006749363388702325801230331847073354210153013879641317143,9321347339181466525010233219956230874897023427728685872029292228914791894676402470914519907251704039255154456,4398207114772507280341700604203222870451055735274378650648761977964867818660729042613817004192338188128187575096146239257,4660951431708335041171382557861720233486405243088834243802723238761229247705632504467166532861066233862266650,36348583891762914732481499831770908,5003421929949126512402561373695415767481461527054038230417760102351244515582615376149703276791538482782400936650681196317,2923872924840597328651607569360796778831646,48102813046639812374917599996097883222378613227877450866058066892610516940615921264063795273354320844799464283936,4716002118273402929695704862189640297777520929478777375564213839425850759490724976309922652606571660653469473,334986307721145343909444280301251206947,568963797815901823857101300324817105057959165197274441386237498262509046590419826921047362313556844453685,40891873363220765035453339414568758,4912455596463784758249345556279,980516218044207988565208047416,4446917597287732660918953353017,4660951431707867741037373852260901724634626235059913972789700537375319745357742759433168693840447281131790139,66263461247825412300604,625545331550389955686970627661356851798679753560948264435899341476693071031306255968822645265546616316303484269993789,568963797815942566069265788146209613296085387996400105145107796990886672910942217291536448401818121248574,625545030881890910808221574367743626630274533675717718247267471618023531615408046752224913841623248466433005406232383,38182514128550852534578166597721306928206858117610815264872547444293931358367026713366873417499845711030648938307,4660951431708468499618915450313344935695269228371489381403284294177386029162798708718397369341116816405143364,8238815992434152783754131758473609543176747114305350358233611679174831782702047851382193248969902223230345036,568963797815901823857587263986478155815771756438951850578368300232669659700445841572649668353356338405203,312791155741088583963264340768532946355870581699467798649835908663655885687742682836712763051312349744139872015327060,7358112523893965311071370533429419723180438427962198511526731520379033904381133278845750392050998789449817941,4660951431707867741037373852260901724634801481296072223836062701111505753268285732218350172137930927212961623,2743953286623081465093377384593968649421668287223325279037179157871257469405188278613410822438957891325410321495285145432,334955235183481624156906419017818438650105992092691074101218158919831234058250522291676125786005601968433874719579994,67798660243220823129543466655934422875,29857420399139886651762124353085276,22478465324016283362044947534593791176062306608933480685872571661281341189367302378401063451586544414498783319275759458164573,33055360824660260945275592464286306843617623276391095979480263221999394605072404442891571467141570083584479397381489264009054,22478465324016283362044947534593791176062306608933480685872571661281341189367302378401063451586544408452825983571712458989407,2743953286623081465093377384593968649421668287223325279037179157871257469405188278613410984737859682866314314863700189024,33055360824660260945275592464286433140843531032648575289056413041298058424397664060070811981562383765617898299782320151961441,334955235183481624156906419017818438650105992092691074101218158919831234013632696345132439818948209138083366420193124,2743953286623081465093377384593968649421668287223325279037179158214572395366322047640284020245973659770728460447972958053,334955235183481624156906419017818438650105992092691074101218158919831234013632696345051310180534340362179323084513126,2743953286623081465093377384593968649421668287223325279037179157871257469039679048459324946996829774183551041018741759847,3307908781126934531351048036200,33184131783868959159153752777826153,40891873363218994148022263297613674,4035078225666535759921336970738074565871291903856334958432648314657353624049187509854700173384196112259664428128127786859,28559851264039846546127481236922220,40891843652655542505694842486267757,289791419692917496797961727574533381998,63215610884475839720723060003612237041735158570863,2743953286623081465093377384593968649421668287223325279037179157993863105196592471142715736493168794245518631229588610928,26444801136757774955756439382790417415032734610377435879041890243190861832998507632561181531474302283664228914443972987953009,200727545010089185018760643022959124339,20991059131031532993143287914491995589054773853387362895005063621299287421986398845796034314776943098721379608311368433901428,352713108083674427860940265836756204701192230614675545119994900824890521144027655622594461884276858215189470509968976837443952501,24957606775118507691899896255621704802211894221325274409499428813993112428506987043764735827200128092698538077022816139583350,2743953286623081465093377384593968649421668287223325279037179157871257469405188278613410984737859682866314314863700189049,9339695328109387097103119786970422840028670578603593402436008277609335269321584153018246421938147382633013114,45615424234137910729787792283437562055027659504793099806918279586665644035370324636036590356493313051270309704342489998139259,30411318517638058633253197546892061800756037084644159412372881761780880939333403143807624052851854405509004885759345236746108,184143587934341393301872210203392337314302415740383073778668107072255217362515074971880357652541720894503558303864339570767273853,3712296990905672186214347074095098102295307947773818749359104372149060288111296358337038269190354722740514959727003803520,568963797815901823857101448549547499783311748791385156736933230213439561807388917707894611245303871938433,202839612117928654629383520776993129120872321839128021033406295784567312254580548545417048459810160256621895329953486385907572519268132167558,40891873363220765341768491141439367,335790075101075924935944345172180935995701637711390214317727936027563432474208260113131210893681792577034296187265497999670878088,40891873363220617461566728757321609,691526884263385011609042752215977612812172,37105327241639814133562285858899385156994496633131019129132057389745926729894033238876596133219949153779257537153095692296079,625545331550389955686403243880735209053613055762633662156841947134837715822217225224933343427348699466588182284443553,625559760996018518117755396846038677357252113871589023784538596812774541733368246129025371440752651225674681048735658,67492380610020579504373151804404906711785838615275578831848702314971467042583714361614503295238020894379965783990,303958825459891775617879953782994533406161609984929890232349992220495639601121421455974807474034124775880115060848168613053571065,2795155025373020745532664506024595099827240541518651012910787769377921710939900018137968598601313562467273880176936656810830362419199]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61209334023177613446053124446968908178674907972541371345330294094465544898894653455466054835140115712530688757887893068018126384061453655131379394355684975539044572855663600423065480231410097252573768535196115734528883222971742812566647919833888129169870683834758239909063643772463289067091395168507914540718814453503456806540184470376313323176031923099453657924350980116210390657270968484304404318977175334688666681339843432676058046166338432053403262250289572098545228359885123795430893670030419686634213221375508494130008499890575359723374366833392839706792602805355508598035514595867244126714110348024004600275321987882684764403454184452401030070842530149573613647547996097684261758599981494887764229954228887952113096315375759395189285354841622431849145381674269646644766336369272650459175427563284258488954118341116230645159446643353247150996172984769566176400962864106320293349753032229747639459210974486567755492460434366691208643872542408006838582743855465762716127555179865898274467378168900502878225684977965600047160270420382166115790949465518015497173093256646684730412716630635143472549056977129616127650004179542830118764599100822313669357898366978012156789709053941434391938336552726808176225068033406162247013579067911345772713688556510952530362608183454803212177465710557331077616049466947828771010980317972660543071447229484330519173768121680987123975588284278974565062206314269579591959804684456193351488763553277688313755957234794973889087739223519840550431966548767718704503687094327704553215522726503927156736344826321127578845875405716468309468114495453569084962062743526206031777321946378395142180057343746267038448655732762780235005768796128537134556360170924462103860645917758785321067177789150405511188923695023916224477848417387436002184994055168302978408848443743581202040853783769179823717474274228820314713499109441335835900204229934397809137723725692122691252444722316270392067946005065441346432956096292988173963302631534769300347681927865260526421044380297424823614314249090449765294567494070794697411271605954663846640297000692070427806313167588250650320316109181972210573380027115896607650823587082896365637733778972969159959188227880046648501610229125899822584470429756997330112605843355198588762943898524605724259212472605287378141309784638673767248400117059807256329683036927627792795945978117485346523807143251153108488080690159054944449933584691850818848209923554171510361377291943695048737088907433112060064718129583208447110001663610913827182042604932019007024336323229060719154626232499092224453244946653116436132642280020480498084829795718665430139433480786837890611799903878977229650710786195531001192556580813003947385628394760170863550312131118516906141016890794870317514423702958544709089099678882679876432011272105263206439814552521099837205056368813658545524165756939594302331051061071436050780246967392149092989318021956983541609818182575391532955699708750963555425767387421984643926683864989409269679537770020672699659781525030574539683164672736312372008771035638416560055583573901659391604114685885379530381594163743751422644820070484551516176867244569920887873068188659534081954180568969096366885425888065282966035042320412891242461971632112881336467202005533855127491583813941592894564800217229929890233445159318950302672423235563804017557785829431138181374422545348845384451782705649612805496663915717084479669848483043837272802812507319341772789654131025663842)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2040869715382166119257580038500788423624076774177947506353672350920029346028557023391309382637848773012003328814679560253382447964363,38182514128550852534578166597721306928206858117610815264872547444293931358367026632316468003176904288191473885479,1921983935365441814892974800071802889544019,2743953286623081465093377384675456056718149894935146822929740361498723201096660318624825128439160103060620665484403122527,1005714842826434664493399140304400126811650970805817527053485845252446339168901955506007633957863374823782,38182514128550852534578166597721306928206858117610815264872547444293931358367026713465913458412152068376180662631,454392566466302389269127259321378767996753951756289459313436423301451078178101441957525650086523476887879174427091305,454392566466302389269127259321378767996753951756289459313436423301451078178101441957525640183003162604836975234097515,238974214209679773093339873512862498441829613764172415231014016732684985909584371285800188483872458759752775154220387164271780209,2562385147830997679827061479575821896547291805282040206531227838810184224263725490636164620811555769085236892383662154098,8239071324155046902229506902240656553642385726403242682951068322881830447444311991441391869146695701905908167,8238815992434152771529925757225421108446319378865300258620300666319205794120940670657146487433101136090997241,80722950300763534528877199076213160377955904160260002616726796410285278980932983925631064322975163902331063476735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 282984753276861015963086973380311650469470681074826554079557966651151370786968011175142106161527885109743236853741997394377471331573068913930553153807508514976540499361081340788908557481758782531381885716720673038168677569666974771192650536145658217521538074803902752083744163450641594049498217604983952292893882549804353925570269507486700253736558882525010093004675083481255400924473452511660600361960467745202388755878615119382424287052076098023437465477848974978152232760873425540315282153558579509860267302065928463345930923765218728653849954767083255804909778071750439042960650714039851471111469203314594347045024229341519232426261587433981145013345013365162692109089337580705727098429388100056336469516061445754792967992263381318207181825698211782226953870911564478262945818593559269394114217570506177613371630195026594599797576959556067386342105470387756469849290517077978210001744022475441354106771590613202672532603307988890704458194028145067843182574369019099624904952069611695483814196296768762459676494185894971928275041992369675236802711224730254316916173238674019484728789793229628774537948593420338198550894341190756389451863451639150692587376809456607086152179112260184333854307589567617914530410536556125358621683286151125810985875604643070508119101261835125758208938885563865182788349446033848576737361896597942296628433184679513781649899300217012955306613312858891367365942655977789356222762409547694714220224129340288576066832772089614905363950122355136294190061670256106178694951041720058556996824273889443875852243741441260220758500609302922942157499946639748387266281469538445974673746016197431692968112231314004117547857618600757048008191254544511513535823224933322962405908069475602710525048878224821789107616679974667737751240200729425049364129372713567857409986358790769665084475605624097301786380323940013757730432450522696149061823128945229167620274517937218268966832267353793785182088352056414777419118466628569889987277745984408769913549446873347765728608364860405040547409046791880436909138473499011172778280182489338328910295599458697377912090174327245295097741585786565157358562243737642958583231603167776144225118517691297322099475335939981426970449983234736223251278745742295993763692388051903181550919849413161260173400580767274600979593740595911815711046109476057811308205322408695588032015861199908791022948739372370079155571107132444653686563456799081308709493061000127636561848048056811190816132690352792886532614625160506691787689989342556544430868416094374642335695070232203436368320843492855093341968180505737544458417250570943831940714736883770515638107963172262878950565730279921560803832558531354352394583847599431369036234432543354420302388132905498639519738834488440850397322422345581312607152573839252697527585675158582948156501188732790639185476)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [568963797815975158644887139923589908427099938046976928639406451970896851158131887392332661789117055607346,343611360027686931152521571837562430274,48253119771937337701502526754292400792130657086253819496034421776743468686064184581770084841521176039899934073787,3238212052350653812332205663610170140992588524871468013183968794695960088180242521886414888617005237801897746473863455678,4716002118273402986734204837205125650038599210393007678921374910903994324999959302444300079749513879144735679,620619780107341599813061331961233096462232582385439578425369684889824056401006063447609350090356021149448518548693952,24957425206979715608114629939750106264702581319713755276738780240658367729555698236494032500826998752864397703891687569466306,388075961733464935182214086,45615424231674984637315874580398620730869635611875708722891657316365980224635436966595479066959564086507472748611664257065927,38182514128554680323515767346210059222834310866754801229654736741565265890822653384775465642380485846522572940233,719027515827675725542046528373545420052567972406857957508912316258178316529093289452325132940470267257816,2582562669242649678239882436425276270706904058000349824070098020137117357719742539479254294077968598752408032971191329753,2582562669242649678239882436425275275817590215300512494037629102852808417070663200519611616797122829372412090751670920154,38182514128554680323515763863733362296574327063909798706033078431107032330317106124864007989795639318946584306651,315254232085284384550766898977694735810158999640892620137274692191832237854059527803217043377458133951593364502717404,315254232085284384550766898977694857264019136930597901671963330512864413891813467326697302425266727778018453134353373,38182550829014213366999732865233822439274904103015960523882070563815494931038866435464425994812941129435532338142,568963797815901823857101300324817105057947646665373192943942413478231145136884947769987927254513404191711,76360477402574574240143222333208358629285029663738659963147814703458559088865212023711767371564906813355544650722,568963797815901823857101448549547499783311748791385156736933230213439561807388917707894611245303871939555,610791224624506847581278635895948981665052524742711045345911395735105245811173873996120134671843235274412821298914291,341201479937419804486363991260662930441039541359849544339577821469111492961350250221638074583390699819445333883081517518664344575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19553754762431337202838664215349842587561883579008491214898949609281247925807493064528690452961646285621710285001724380105765700520937830412303300284354968101897676437634044655225704559724656587962565726151727896179672021684106345532209075077968885611914824311289358347961019044967821892872153806693554466330632828491072704126780462516482208905972351722857873777115918733495629524227102701358063371610258932628394059893346768698696641509270140393491331547109067171259463070463128257118645752512009740286711132982645338456806413896332988440962827162290455919044990557091973742830064411680238846839704618429636386708293002998700448920257913067928606007727691915554093084097106755339300734394145805113968828651214909981714166331243169833071718841936332774157055758928697709510160283408377383167189197200300127546718373251211469262091420785701321661833485841865345372776438811863183486713637452829732763232649033821188586466197770437945134713136423280266390414943334990475349272907201823533327132239160568203769931730065290684227180543717456917825782395230255134546436608359273975043233472296210421370235447464827475758155163762908471271644312555389649370523657431038873154531093137624695431477122268056064817466352482433190963487073468973357935729288630759021749524152723306038519071265297263475973628210866207731008109807622321159162459106255773293796652726809244339740050697639868745299363273639155856326840910760386698189300513679360958892487918326309218064172104078833542730426712190805507852562355051531252328605586587030981434586088684102873775729958080749075201862691307658016105862679922620821571148768479615178782619025097649333440688119496487340525860009095821074438352653548456154439529142784455079221997524483987249331707418442708962355895181628680954509013419772076254761737768177023701412799762597818699776829410510745718883581557673849300340637980327647291420029471249089428575375464231425345996381147346931621510927500644865657688394641803871957806226339483876697138676820426996199462716244234655650830276480327231670233538092813805645899891246633871906071920620450036288359681763316192942459680693452064006932201576506065029234517821350085600415909913088396867437415003846404165828828618952261242184275100005223122429939308688028226873933979603274085968140184102806784397822441464790897598375301214086792009117968878575003074789966148377098182405052218837578207721124543958074829108586647128215220795110070116081651404550377677515696974433783423226004223095088598313350714431357711416635390891524763895404179075242388908046822562432964455696325775126247551036978998602222720054840951941230037429585933908237980433005046383695510784139946751331747599778246316668467009731940928076695802431636105422793045895900736206287377055092735152673143274896085164840493353461018853678650382874597058637079476667289513)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5003421929949126512400920768765613640499932524691684669231134465005059052599267939151664712935755072652689378556455789664,11107034379923552820484988155991991925189911793,45615424231674984582240550549660189141918607240257507719698115454228477412172641899129895733900320399753337356852421583807940,87771913553183071965581851608098806158760738819196528016224571756153779130223946743561155472372377034,11419337369506784039728550249702290427227153868,38182514128550852534578166597721306928206858117610815264872547444293931358367027443632659189872287330477226960333,38182514128552493072790980850594606803066027224754970360112414632053490989242385426888917482995676968487676388818,41731720415032274118442014898729355191226667870231579451061472846230250555859087192329934866891293028404182577588099184960983,5124467356060794516985476131077052317585453218769792326629901943828531664624008582256834476131478606696267422310584133080,5568289091081287930877650387505539031163847190710972842506731876504551331086823438572048144109264353517030302503021946334,5084117238639342385668598431426421526825752640127921827658850958881777595002425607991084778618588311503654522974395016671,38182514128550852534578166597721306928206858117610815264872547444293931358367025983200127687368038162818123539938,397742645509565734193309158,397747367876048603838522860,26694136973138362909997292354872815,3318907361040869705758953137735264262065391842657957076815880655226011041494875575855168039058778786503646326287262393846,568963797815901823857101448549547499783311748791385156736933230213440891278803362279043906507675223041528,1609774043143780639853392816774745594908292422959196879807198109882507980259073756036760535435105046477262794454846496190875837096289128620860927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 59975432660502506920311418815545751562630463569327652554754183127326252971810196488986115313608763545199458142036498032123334434846884676008639730237955308561982168703327891655647822727744377089596885505920313320696900982914804626078156691822193924489900660431312808957742705840032950932987212770439106637932314001372780882369558650866992901882900239512398990329567190793753284482932372158326803098633017232383730923281946893609567647740116114578702703134883698164029047956526156634592422531095461751324839525271338373066369526800253172676132762663941760758732957892309653152664242392981442563363818000166010775379418490455856479459407414688631747547811010923683859971897622130246241582739543246237540057286505047721012890959853619823480589976773030091662922158202128639433458414838588037167288244847733245805913037959607461797535143525235803137681741297747236207441769576347895936309271775877241878521803578926494867841273342765965723776204785403619334383984769080419724063354257459203774573486499598024128883741469400227011800781532845741985347793624689881925279444607123120130470748107736406111131024095433153087876904787932822301331518314349043416875727448591576121308801403509931349931542587013874457812843426673721926666617728616403583337926257159326203227111945379947304519841927600855890802717286033231040320683244976347370442710003866405593155946553642403535899256098257327113674524150017623536394664975740602731699275751161704373987269077339967509196930334734590223658897760507042348840977958303427474935973014610974505460573505095511941717536361625265866087710483585199963493227942059467365249666088440457280353106926472773266609699607765044741782583285444077711672675235080913209255980373462848402689451200410038073464345083148273333535038636145616121491560844420201938530336646146205258944963006059240503828535415892863246989089325080142340781778718126227762250133241782050832142238574470195169880241231327847096472096592553908603810639306860950366843396966395854377000420110773703083553648405112192210111355442829504465454731040435365301714079806442403163567677345223017412592466124254898866533821859635709352761909717985865460081737835498047250745753598610164484189569589770771454322425967908055252554571674638360737031362103348820521333299726053578261355134285811438984572509437331339097226020245241564185274956351902172841766092453269815532790977517367359895525236961977070456932713453781283259579686589143967707168733863093373384226518844667935194404996281005287316055356790799519442725251059737992364725894939096773815631340171982941595009685647440995533226595865900241909719315677517764779001711702076382648800541779512775936375680420424449232081622821759801786863535097015170830742023955370557871758124345032710840636797528451908535668933287354910400929706438740669319362917464804477)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4912447133983029388669789578768,40242836255903469112285819234067985,289791906777763158809924283651164088036,4660951431707867741037374823743577995869222517056943257567276124126320805897269970689101706961050850180572904,38182514128550852534578166597721306928206858117610815264749941808137062553520881149077968884046724318508234155834,334985658634514376574805911455626176317,2562385147830997679827061479575821896547291806187107655938431210244812148984550253986657551240635557703482497182084474686,312791155741088583963264340768532946355870581809949665031546778594337420530340607176105618492720520178512263649535807,312791155741088583963264340768532946355870581699467798649835908663659174244865319357488655500431467385030573635512129,312791155741088583963264340768532946355870581699467798649835908663659174244865319357488635693390838818946175249524546,41979636580850028683162940884477869626731214000479831903360043492572638882828316282368279957801592912446390438939799096239940,568963797815901823857465847180714047748839290069775380646703149805228900980367603297040986835531012876101,4660951431708401750024043286360829582349175795494488953594548479513104434983946374219602682416688164319110983,568963797815967010500981801979244834644346300534332722765831788225894306596334469867133608442292322019144,41649108596454904383660103832798128087034470170249275477072658972089825861343082552636631731585238036707906940744795770955593,312791155741088583963264340768532946355870581699467798651643713963447249747727396172528309146905516267258557061244746,2562385147830997679827061479575821896547291806187107655938431210244812148984550253985327917596658568797170211176778409803,38182514128550852534578166597721306928206858117610815264749941808137062553520881149157197046560988656101778106188,5406898473400205948176044030722074644824177374317886197787844872509854412248948802923378823245577323560942266009167963981,651402597448274785330522459822096837022152646672999526044784975280745225097616770507594135802044334118011211652114254,641552095899176165527452699797060933570882711855383164377797901929683794654742467854740569238323105207809554654537551,79967838809715181610922072733335608009811874051465534871814599774922607126583440344024262524750965363901359826768,2562385147830997679827061479575821896547291805282040206536164955574375871043789697070667272378269408728192072926309230417,5124467356060794516985476131077055800790836275907876951760991532779920541099102801758166623529175610368897360409839904594,568963797815901823857101404085385232653892706140126916395029030681652141194234326812795153114607315429203,4660951431707867741037373852260901724634626235059913972747795630876106268740341927237367992160637501795575636,41979636580850028683162940884477869626233890764070045261204661244425818042727860131570932240361128935553230941927265720706901,4660951431707867741037373852260901724634626235059913972762762139196080100906463871672328449384415743352874838,80118145535012706937506999491530125579563917734595667343539857416537590370978261942629506724109490792617021122391,38182514128550852534578166597721306928206858117610815264872547444294332788116149098213783533791664983201447782232,38182514128550852534578166597721306928206858131097371219671237621379079654582593649337810400809151781697065428825,655096535529186767756673619831485300816378872229605661669905201356165997581036879506781238683768041933933603190843226,5084119701715686570274836457420485018543740433826740148877984533647510603348175712448559456801583786715385221473057744731,38182514128550852534578166597721306928206858117610815265093226802178619353970629415542313384310490712837063812956,312791155741088583963264340768532946355870581699467798651643713963447249747727396172528309146905516177182166467323742,38182514128550852534578166597721306928206858117610815264749941808137062553520881068007754009767838045118027376479,4660951431707867741037373852260901724634626235060315780881503333979646261316853468192143520205553482479019872,26775329121152899255232397036806802934946936951858671421234815664578123563354103114785754886852161542743942049645575924721505,5084119701715686570271008768652115244999302732634792902161343308335165913962273583398003676528666196153111566625752065890,568963797815934417925360450201864539513331750483755899271533133245884128349144799766337395054993387661155,620620080775840645785035250079603729402952944737480346552483625540996379005066918266525211391000990252047589192083302,5124467356060794516987663682187239944244082374193461715222414889079306304977925187956822539733247798909575337121954244455,4660951431707867741037373852260901724634626235059913972747795630876106268740341907430327363594553103409588072,38182514128550852534578166597721306928206858131097371219671237621379079654582593649357617441437717866095451416425,173312846941681961609459626091139115149948527232645085191614260178658959764497017268989751026223236381813233498616741735704930154,76360514105272211387500395981109863729315907919678775765045531707270659268554408519036444894565263686345867503467,312791155741088583963264340768532946355870581699467798648831523292258816438443062361985502699436127755057527538165612,660021786303736077658208499844003252542013839638413842503398738031696712802408694624673680538741659101018786055169901,4660951431707867741037373852260901724634626235059913972747795630876106268740341996571682189156789874835171182,38182514128550852534578166597721306928206858117610815264872547444294332793562661054380909168406474711062871648111,312791155741088583963264340768532946355870581699467798648831523292258816438443061032432909129071945853269494284265328,4660951431707867741037373852260901724634626235059913972747795630876106268740341907430327363504461319384442737,22478465324016283362044947534593791176062306608933480685872571664093654463197640987778363971257326310116197416504896608380786,41649108596454904383660103832798124012962456792874220886147815920148915523440462645550410079944300208807503073312470741395315,646477346673725475428987579809578885296517679264191345211291438605214509876179619181167352520183719789019970154899316,38182514128554680323515763863733362289335996270395817274068432192548391312778637157043028351105259538213924611958,4660951431707867741037373852260901724634626235059913972747795630876106268740341907430327363504476712815667063,620619780107341598445929467911898416407679656597447046795474483501132165743586552393412260325694300059706425253930872,4660951431707867741037373852260901724634626235059913972747795630876106268740341927239786434257806705435977593,5568289090780637735029538979053754273762916327092515371830306171892178457209947530460970346309410693890879097424348030842,826535263452210327648803757840830745402406956274121135184111168672673768451442297101535105306713185691515,2867112422477323975122360096216301041962619550213984063692511617327980108985842025768891880363034262297810669937138674057357893412732,38182514128550852534578166597721306928206858117610815264872547444293931358367026713396588816212170772981292836734,2183421827551878559350488968792860846892932,285799435537612702230394084892914165638,312791155741088583963264340768532946355870581699467798649835908663655885687742688818238744083434515843186168745273224,493794572662696873403054247443744329038213235031104007092932656003642246744022084858110132805506251896701981751879562,29171657008017550426433090028425597954324904023946828031129640714439085194041060947973655820785212250946383685817914865330059,60277657795739363828296667409853806372294151561418181276745541469478152655699636498772799237767168563386966452115,4045165139252812766758203670768893469751636955070511929358809392733845567514011910348901275971977713875891860467869656987,40242836246231324289216501672093596,493794572662696868481406299431470060831486789972501388029480326208364868372305721779646765035282662040488266866730917,60277657795739363828296667409853806372294151561418181276745541466555149381037830662365429572334602524075101366248,60277657795739363828296667409853806372294151561418181276745541464362807624057366403875237922791535325244953831417,33137992820759042277043307633807462060861939111266026498144412693640300017295142359929669263229184016023918494284618221594623]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 149053582568569681837546381406448078772114833047419905244024190093029300588051526286552451447822578517258362807284635071016994347286574113035458947910802535892149626061153676954137336357507680739614154527125462388930594359569378162070645231073838933336724895549807455292549266992881319656765742162275323537002503757568344036492232575854864729773429071512369925517602466997699706773543910429376835126675931309344802499315725216679804188168343644106115706771092284346974859105981122328329109776796505102671192661633641300474775572538823294627974718565219374010546203262602800779686866533249203072699777266518913700266567530052442995548493803105750282582115088808029073422138435642948477024958296185396028546027628968779855594896590159052240264184303287659805580483674498956182017842463602382800864794658671085665432838396484385665059622882475624209399240919985725664825970143890810246125288141696260129231780184611497611436851016255231215579773848631006473511825871528963341620162452984647803188045316524931519151544278934050726612241838730998639939930364950889379681213600673726877172855781927621215198801759509359091125612947452306014974747819082685885076398100754947537219435362177282257120162126201770891925952422419167243272171577168469786925610781727328109676720074563228741639622188655370787522836473546393064721982224993032179748442144951335374838314276269975294616463105366315700515838804699864935437580861931085180079864231360415711322001445327287173288148106197924843220276533021159650370435120185904741071268457406174673552442592817003664582464927473520533665918349504267168832492673724213343208751037829813081082852633399080410419193382498741827403145606401312524473162806253927600157746542542796434943157005636014020576527073325196685179195703726240708520269326442664228122961809216845367579482836860356918691643796002233556308038452103131146160698763576181023589461740315462814607769845395527310786835029462909092298292036065121971502850286656363545088050430133308469623201612129784940271162455297189947299368159626861689583488676956312387091438494369293711422440194468826942453233110416209827113829722377735033912612946752010853271763710262747924558440587628679636039052454519147814789088845894902243809863700121776896121143372130113222494452814849122289959440860280102147504430216916875087477331744886305399856027852577431563057884501406774780087453968956024614503133930123115447475028709647583856836648512596535335874767383759114060397635116628003877008005255443132755027243410935828798865566121746777998479160294238067494895932817235151549843110195256951514604872730486581454297197671777204422630087591606531445545662137727479145944554362705170253943765829671795882535884285940332237188406963734779171375890279818888710893915072415834442176288213331789394108083520862916242233825380816468455826015601155517647216430083864513773175635397559348413582347662530045829313839047603203222711213442928720241518095318864160097655799368657821719336872441452367948397747266392992635005663840396384379648136704097778508418582862500844938805481966928790403815487278019087211202439228047485836500805033333494987026297452313917344439676136414221174060)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [55467842586218553377579011147629244140228753701253941980596173284242023656851950743598148714548538138083576621125,454392566466302389269127259321378767996753951756289459313436423316417586453419336553388036648389001741514417174063179,312791155741088583963264340768532946355870581699467798649835908663655885687742688818319952954848668233251374812473721,4660951431707867741037373852260901724634626235059913972762762139196085545424334606687743863378134651375823228,454392566466302389269127259321378767996753951756289459313436423301451078178101441957525640183003162604836975234099582,109644420801013191209306873879275019812292433128128652380482277820253309122217705975796287242602916223,368943271415848373889560978916388337131052557996868734089670567503093120910823307183048958724883374412401764118400185362387413379,9266303372397704808731573518468980788317905867988647125059590096769505745650278835520839461977061022777846149,330047522103732358644607367,5009569941120132083181889936788307426199481248092317359399630958451253006256213611541947182610443355499375058,2754040200209358489849569154062027646357300453243565088114797882368227853528195151085081101899368979910853747493075790302,41038396957656122025426042360955557444032560120761224694970577555148131406547796466957194158321263404679384115680,5009569941120132083181889936788307426199481248092317359399630958451253000939058209752300411708708566289459696,5009569941120132083181889936640082695804755874116360436397771561377528116001427097799070791934193508527745522,336186547877118951632290139020947926581514732509275952701198750652415607794443945055341355575803148731404526603577843,41038396957656122025426042362169814435426150384372263808201776811632664583692764854310652013346306674838741297656,611519768203141123435289298906260094702728988539594779833712482599993130222475299502550650889649030015482,336186547877118951632290139020947926581514732509275952701198971346740000802369822687113994842832794531914636540881407]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 498986069665097623176606424929132246376800816358248732006734832485465514301559714057661764414134329480392101276790576436901895599176565130342362708779409910632323488446909994480612970967570266124305398167952511739410000018937008806219144400626637260017626046887967187587652625788676516860939210142656843861492714908640624704790687228838899581855728350659304848905384407562062319231325062285652781332367713653069883109511718267383723879935407221430902413947370140146135933292362005970799904137526923705102839160821641288508946381759224934340419327423686424448820152590023137891398935698673337337788900123370923891007047728980323975783389309453755064919430718536461639117033085195271460847459705769730400137106546952784305649108218667563761382862458434732204824333054510430124998737075238109978314109271940408388201394509232563411695312334251668576423272271978832539429618813282505352808356920403502349574690098805564042529559815186178399057880359221750008432305790045157572345813125944632812667193482465198011913197644749171199059807438546820795660257350144554282407208536098336314839041638233078848163964491036813842055857422251585563896869157015123138365583149119998312995640785507284349652125749014031792038924996602336154792832737547102840074003632745392444010754276510397069178784979973953769177751589583069800844172702089680311681626052366505947663740053646819873642863603148336784874538892113414258501794502260183191087600638261272640005429640374393696781427898834576427238917531115312913782862787295652052421935436659224830690748180083701889744612606247384037703507894143039905499349798654185895518676864100932430403949876314870590182118645923973449140754842515718886746033260144323167546201665215623949371365255755415564560629960457532406487990825728040456478082961032939972984281931122781637337345452633289722159989952722218250135137563127698138831555115390931349305262027007742541409811312120226629980617689100890856242122121594250675342947062025066064528300602667839264852060018225129224426050623921238827080381841830932348277951507204034346330240855533898138823170831769766153220198926113638341630904388315686744040224963986061238324189207023332337525585401174939235226279540114152848564699945264499596892384189947152205536161707315309386487042463421322112329158958786123498023604611707860724331957850182763349376660621053033504239135169086336812718389724429030584591635761275716436328832913436423468052536943286504276582946562170418273275159555432420079600704687969823309045363020889530762360335208771957513700027264019779378487803322793581953581434009692423197530362532013348388743539762921014139040928929309034666969627366371016743269208060747596359291314557659304208380763476942304487745046372538319480495975253947436214160417875119562714984890998345485555271208336571079185956589961988440419551703688208080175026412982678053770510516850655409549214836)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [21156353386435786329279739512844763535694768694597412382853102400307819662110214362338804259678463001172326894791838373358120,312791155741119941210241137579162520288604533651398357591647101507836494559932997465081565753514593691748491052821258,312791155741088583963264340768532946355870581699467798649835908663655885687742682836144855582411431299994235569286046,2562385147830997679827061479575821896547388147919230194512621951544287332716620344630296636224729680682110424965275823007,2562385147830997679827061479575821896547388147919230194512621951544287332716620344630296636224723634724774720918276647841,312791155741088583963264340768532946355882342275296654603591546819371012294509319412634578811445424763201274240936866,312791155741088583963264340768532946355882342275296654603591546819371012294509319412796877713236965667194642655980451,38182514128550852534578166597721306928208293734777423657664983742599000524232094654862619483819021577536801975204,38182514128550852534578166597721306928208293734777423657664983742598955906406148030047014012557415322985166908325,2562385147830997679827061479575821896547388147919230194512624763857561163055229721930816307006625298096207654102426037158,2562385147830997679827062647754852197389128177035346558608050893317479919785556016352293482673649806014016412587701414824,74707103424301795180449636197741809356289795872057828129068018361950931846532880079820503393547046992540619353044,20991059131031532993143287640685132976516203707755238820896806230422211931624309904281734601464740769454085253558530480384984,74707103424301795180449636197013249225299287003927139661435283350281945157442267112479739059668242047203461409763,41070664446242025336012450876819311902824433659502052203324435018380386030099633821106022609650484077465281022790490015247359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 45526989735577996021614951920174963845298821213151670654060967429844753582200547736894149477216731963309985408774575485962252778517894621423189119096277980093979253516487119864059401643238573361637510928741246730831468445028953332528137454144706969789097875299972283588510902586379333089498898158123777049325232902180946985921827955086062138432431450012314692545771564334186570262323589120673559032615988853021476833278406352566027009081097899164840826055670366611191705465735733354472149262020706515733083072827162299781831316895490696290245774796988999974767613278181809177290604528313684933392161726439459800648050115348815233938756768967248937095512588218729323147712078484539401011854790704937221669624541397215434007090343420885747078529584757052546546205439733825338913121893401090804662102798080196899958118302534115247163437460513079409781961535240298822256277320154678245673898623653974810211982772064221438362537719684904501243504392232910418045677858737646856545498471477553455476542898079061956786201554453666628513531131388899952651190388150573580985394298630428793401677411300314250780898996161361737316979912388913725890486940214840148289175977238433854996320107183737558194741886159413984486170042620831290577543024715563835084744770470775552720813890636131045248793253447843573395590635808553501600127913564119835249178740398221995510250703290959507061419803142426570278868145278745556221887389303205742607585332958099833356010661941344513192856790631427796406763438950372565262968642225870724838482346363290168000500578916192123264973080604049076040050901693854410018951329284099809824472908092227267466218869945667576056889375942370583167469565700175637592634955455397090511073103943631276326444001233044537825650630295384616361665912253548388141765443293526705264845586241964838795548502610178972630137399184245761286232757860089334293182144547069549508999901089294725655207227464917562355706821860941736165433651216193355914221660243847532341300536248471366761599355037976423758037471830213159318187341207291383832077881849442074971265440597087253046210968447228639954028180614654366744188585787277745471867279160950673160601930988602166755042916788345384290364641421258019368857854984187082568797119700024018813360470088115475965889020616357617503517039013076293754741247931604445378615975474200765477356788157921046607127765662345353240870717825670983052286022482393200818357425338071832532569568695049427409951168554175099336430973710872604317654372544898669835282040033306878925535647832822879338883366355967606498624817552732976741810246477344851610136866649931663625668782002093770959825830199865347475934010901521283777232312858164291402624379309283636085419365401182207823782686957827412855920237822128900800666736501145655098799503572052856339764649956662859622309381094137888512798212260922360826413495475821443673640047552200518333871933150011582412685777446963947386)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38182514128550852534578176545521768219314940885308786125574702272815589802092427858129876288163303763893159046235,568963797815901823857101352210529254336237156380325629508593896292812319994439645342256001995713819028588,826535263452210327648803757848973701893087470482832432737302600094202600167285593903396548370454770986318,69453588600573953107556311074806775519767794535456806015770247310728819015342913626912303561371135435,115656872318617111779566037853485313484,42724464366974307656440419472126221782321946498881102698368494801916265276329483588035945912032542029000938530966700965342719]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1342183858522113439967037958397278068192661287682308277228254382488919568262286999753606046274198623475742293871722580599024034847048963565660703687578734969106135816512966611434443512558792221124164797829734773465770308061633664520874704092457760364069373525027811099634043534178032967823981889025001679926282996491379498426938748859534974334377219491305876848255553067342956018098734739760742427388094289863633872365951516319318473691443565615311485342169949184260897730412575430365981612705033152837674837466784596896479798095805660069310721149615544189621828545055313605762857794356479348697135050212264992819160418078409272857766908047733731121409990144554426317431037244414996898896127722792253772138310855346643438589113361484829879833321252304660099244643663721976611268133828983338517599663387035527368348162707332635925832641127739014969940905975883211279021311714869774691426066137309187887771631260731801441100408110639498918734943019285480903407024811031872415502341919388477734363790223183871541868441162558143261624399325054723622897918726900656869145990963789438526717776245294550322904298085074744602278448228887763306854367545239443492129557140039128816088946801748273110361092591904919435267004659785998872132600916645750344591747986443332271484841827282524648001015338591986804412897313143399985063596772961350996791494489616671453591133193322787403563054544701701265376172297219053794317529828894607495950391165790093895368069334194085179941305941305838306613687384355389538113954719541324528186194611755808942215317361751890618456978846709487061345574051077009549447409337549295410412993543465932091060503281936413666382744033666803550306568936075002929446316994514338148463904626206017484134987718508325840736565183386735097036672610539449747911354177825215821233677363613741963708440835015203551012942991650654615334464093346236737468253243503251746395949763216794509563964319698669698762783808865111155782898507345127508225415470429259156198554469347539130773840155586774226465670753395237226046621727019338544210502897349911763590799741243362959280357839590501606172674824071740805902829052767027511085695498678748956102906321035081311852397616239499001982102284677895558192318162897792436083286406596523084326633707630421963884329315420045737948606558432562185043223989031678690320022564532946472660108172051907389905601151610765183689907443142434819677709528701889606481975742217801719560917533252234955747129754886264678188003567753557966839159097089268959709297315950703751673016514504596195930927178073691044785765269551879448925262500456676935603255143920689512148278909404470426456660460479428543394962059233093820873157313329805866269370416235966310811889937401877338844516483976751472901652924952305915562392108277752778238190627002137535689596279686406358479082332614302730888098526410551039996403309880797303899277034216602913728886797512634223837004608654006623086903668544390101865620763545629339612818612639194539138990667200597905958217330640092096273804)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221264718500135199745004248873964815404606379004640526173954415037348987824217689244322344480]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 33 s15 11776 (Replay.Compact.unpack 33 11776 3113355653770045304836770374557012080958062843958658603396984797861067797383055797590208710774113052837154097104078458254132696853973202237279213008063995482165250574467140320647203390889)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037814396780440327630015730100504103137004061445349940051292960587784 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11808
  rw [show get s16 11808 = 33471151037814396780440327630015730100504103137004061445349940051292960587784 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037814396780440327630015730100504103137004061445349940051292960587784)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b106 : f 106 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037814396780440327630015730100504103137004061445349940051292960587784 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037814396780440327630015730100504103137004061445349940051292960587784 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=213 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b39,b48,b49,b60,b61,b63,b65,b76,b77,b80,b86,b106,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b106 : total t p u 106 = true := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b39 b48 b49 b60 b61 b63 b65 b76 b77 b80 b86 b106 b112 b113 b124 b125 b127
