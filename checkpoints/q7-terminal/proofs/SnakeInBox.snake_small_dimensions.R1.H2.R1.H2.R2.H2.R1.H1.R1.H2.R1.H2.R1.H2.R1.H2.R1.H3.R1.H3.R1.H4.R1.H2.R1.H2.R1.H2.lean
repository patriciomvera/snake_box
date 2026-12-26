import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40134926016521) (leaf 653673446876986924340606976004))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 43433863536647))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4260111)) (.fork (leaf 4309263) (leaf 4342031))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4325653))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4309287)))) (.fork (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4292909) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (leaf 4292911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028)))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 65424767508519) (leaf 34638307680295)) (.fork (leaf 65424633258023) (leaf 65425170161703))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 767577834835439091427274276886)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953542185) (leaf 34638576115739)))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 35738356244535) (leaf 35738356244527))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 51132995575877))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 57730333745221) (leaf 48933166948361))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 59928551710789))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4342093))) (.fork (.fork (leaf 52232104534087) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (.fork (leaf 4309327) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 53331750395921) (leaf 53331750363153))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 48933972254741)) (.fork (leaf 53332555800661) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 67626206978075) (leaf 52232909840411))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 51133398294605))) (.fork (.fork (leaf 53332555767885) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 69825364451407))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 53332689952801) (leaf 70925010313305)))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 59930565173323) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 69826438291535)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4227445) (leaf 69826975260727)) (.fork (leaf 69826975162423) (leaf 4301323))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 4268551) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023611969)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (leaf 114908697059465))) (.fork (.fork (leaf 114909770817679) (leaf 114908697010193)) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4489617))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 118208171548823))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 136903761797273) (leaf 4424089))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506840682651))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 88521357615255))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 88521357598865))) (.fork (.fork (leaf 88521223381137) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059360903))) (.fork (.fork (leaf 127005875298439) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (leaf 4456871))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))) (.fork (.fork (leaf 96218744414351) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 102816619602099))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 105015642841239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 105015911276699))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 139100906021037))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 1104319288916514748262167855166) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (leaf 4424133))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 119311441666247) (leaf 4456903)))) (.fork (.fork (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4538831)))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (leaf 4522451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587987) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 4473301) (leaf 135804116164759)))) (.fork (.fork (.fork (leaf 135804115673175) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 136905775325399))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003407855771) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507192090831)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507191861423) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419363537) (leaf 141303419314385))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005287166179) (leaf 135805995344051))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (leaf 4522487))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2105473))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000856997941))) (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16643981323) (leaf 16644137080))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 13423108168))))) :=
  ⟨⟨⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 136353804124246) (leaf 138552827412566))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (leaf 2891787))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (leaf 3350667))) (.fork (.fork (leaf 3580043) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 4071571)) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 11 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2744355)))) (.fork (.fork (.fork (leaf 2891811) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3580067) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4137123))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23019814964) (leaf 23690903604))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 23690919990))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 29328064566) (leaf 33354596406))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2728131) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3285059))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3580099) (leaf 3743939))) (.fork (.fork (leaf 3842243) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 4169923) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 22483107912))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 41 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691067464) (leaf 26912292936)) (.fork (leaf 27449163848) (leaf 28925558856))) (.fork (.fork (leaf 29328212040) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 26912342094) (leaf 27449213006))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 34160099406))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 22348988500) (leaf 22483206228)) (.fork (leaf 23691165780) (leaf 26912391252))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (leaf 18322473046))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 23691182166))) (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 29328326742) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 33891729494) (leaf 18322751608)) (.fork (leaf 19933364344) (leaf 20336017528))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩,⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 25704726648) (leaf 26912686200))) (.fork (.fork (leaf 27449557112) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 30670782584)))) (.fork (.fork (.fork (leaf 31073435768) (leaf 31476088952)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 21544009852))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (leaf 23020404860))) (.fork (.fork (leaf 23691493500) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30670815356) (leaf 31073468540))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40134926016521) (leaf 653673446876986924340606976004)))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 43433863536647))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4260111)) (.fork (leaf 4309263) (leaf 4342031))))) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4325653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4309287)))) (.fork (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4292909) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (leaf 4292911))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028)))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 65424767508519) (leaf 34638307680295)) (.fork (leaf 65424633258023) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 767577834835439091427274276886)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953542185) (leaf 34638576115739)))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 51132995575877))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 57730333745221) (leaf 48933166948361))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4342093))) (.fork (.fork (leaf 52232104534087) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (.fork (leaf 4309327) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 48933972254741)) (.fork (leaf 53332555800661) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 51133398294605))) (.fork (.fork (leaf 53332555767885) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 69825364451407))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 53332689952801) (leaf 70925010313305)))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 59930565173323) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 69826438291535)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4227445) (leaf 69826975260727)) (.fork (leaf 69826975162423) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 4268551) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023611969)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (leaf 114908697059465))) (.fork (.fork (leaf 114909770817679) (leaf 114908697010193)) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 118208171548823))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 136903761797273) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506840682651))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 88521357598865))) (.fork (.fork (leaf 88521223381137) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059360903))) (.fork (.fork (leaf 127005875298439) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))) (.fork (.fork (leaf 96218744414351) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 102816619602099)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (leaf 105015642841239))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 105015911276699))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 139100906021037)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 1104319288916514748262167855166) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (leaf 4424133))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 119311441666247) (leaf 4456903)))) (.fork (.fork (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4538831)))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (leaf 4522451))))) (.fork (.fork (.fork (.fork (leaf 4587987) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 4473301) (leaf 135804116164759)))) (.fork (.fork (.fork (leaf 135804115673175) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 136905775325399))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003407855771) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 136905372803241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507192090831)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507191861423) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419363537) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005287166179) (leaf 135805995344051)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (leaf 4522487))))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2105473))))) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000856997941))) (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16643981323) (leaf 16644137080))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 13423108168))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 136353804124246) (leaf 138552827412566))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (leaf 2891787))))) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (leaf 3350667))) (.fork (.fork (leaf 3580043) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 4071571)) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2744355)))) (.fork (.fork (.fork (leaf 2891811) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3580067) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4137123))))) (.fork (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23019814964) (leaf 23690903604)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 23690919990))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 29328064566) (leaf 33354596406))))) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2728131) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3580099) (leaf 3743939))) (.fork (.fork (leaf 3842243) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 4169923) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 22483107912))))) (.fork (.fork (.fork (.fork (leaf 23691067464) (leaf 26912292936)) (.fork (leaf 27449163848) (leaf 28925558856))) (.fork (.fork (leaf 29328212040) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 26912342094) (leaf 27449213006))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 34160099406))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 22348988500) (leaf 22483206228)) (.fork (leaf 23691165780) (leaf 26912391252))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (leaf 18322473046))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 23691182166))) (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 29328326742) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 33891729494) (leaf 18322751608)) (.fork (leaf 19933364344) (leaf 20336017528))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 25704726648) (leaf 26912686200))) (.fork (.fork (leaf 27449557112) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 30670782584)))) (.fork (.fork (.fork (leaf 31073435768) (leaf 31476088952)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 21544009852))))) (.fork (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (leaf 23020404860))) (.fork (.fork (leaf 23691493500) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30670815356) (leaf 31073468540))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584537099585700466689,299845187909598618921504771,43893531317140859200334999466348549,26611551472501694385986224773140487,43567507215594198805125342282715151,42512821916204311943080085215842320,32886730854116157514563312765433374896712696565780,334986226631124635566015799560618381334,43567269502090665129625028923592733,206045106198743160584691743550461382687,142012026914,3169205089899514502266808700963,334986226631124635566015735788138663972,145237708838,337644682622678749505226878858565652522,271179793743935201530920368754601496619,147387617324,146314006576,139865002033,146311647284,142011240502,3288099321908733349556975439928,3268289863133344097525284802617,26854801702185222375792807223038011,304675872088281061843701820,2341300881777161219535163002824500014649407,2206991148294064896001969964121238533673771585601999573061,1677031139817766893050037790876274155720774,3169205088866370713557492830342,43162096766047774152942870219264140,271180036964453118732863071963556090004,24989711368122979023220606944546973,751328401830199965595201289394025873053751355124289695,43242750948432238402841872903016609,285803329997958015855437189731939979436,271179793743935201531046476141237637294,2911758290802637286683556647100,289791500535351403257753963260164870335,542084126345752457227544474940125506505333849171680798570871108634832925191125557317133053357081347494081,271179956122054270383555546618413191362,271179956122054274810828167504234025155,4912455596463784758257670164677,233962301564954213651421275946368667847,2221506200552036980309000792616955120718024,65898404926958135089754577030408849875317169982878915842855771281901930865252253326870142204286603466,289791500822561956476607493682885169355,2341300881777161219535163002771723456516300,122047429718497046194311240301905140033911867412689,4575714140242945341170752360663,4912455596463820795857493037272,2177964678688214697677821434996383518560475,277023675065516642500246458046529859550344558064387398038277927905330650733492852941918428,2753282619418823563321563877598,41945152189828673927506035142103263,38133366589275718217158620500136167,334986226591504507170974256626002563304,2552298233192830501353602997896551071834067594751640217559963059114876840016274911351888619663612719306870287839053746413,2733473160643470340087429075182,291121134486348403863161126539186868463,273045089174238349363003400061355292829540908858008616298754216090185374757392585937654001,233962301564954213651421278145123487987,1916619174420104918231852760711298420084980,265862475864968302991017218532130722040,22392612138036380899976930207600889,110356576607101797108096338200095887757124739272956,26936099741556029352577140663914752,271055796228620915246825392631633044308531237230511676434466369160520117124377370895847686,25962752096817538833002882751959307,42837340469862738669863241236418834,272547765937850275173291539376073506828832605682903719586787761091199595615414971022446874,274537058883489421741913068368660790189234430286093110456549616998772233603465104524579099,45110475893359959425771834543509791,45434994447018386152554990564086048,138791063841,138791325986,138792374563,138790277412,138790801701,138791850278,138791981351,138792112424,138793685289,41944676733798531495709248820711722,41944914447302065171209562179834155,139863953709,139865788718,42269195287456958222492404841287983,42269433000960491897992718200410416,145236922674,145237971251,145238233396,145240068405,269066503282960056225760342076180726108737259651629834559230504275040098781292318933389622,269066503282981768678203863639045760948129412627322285564704513252947479136327237393715511,146312958264,271055796228599202794381871068768009469139084254819225428992360182612736769342452435521849,44218049870799285927118155486925114,140938350908,140939399485,140939923774,42593713841115384949275560861864255,142011306304,142013141313,142013337922,42918232394773811676058716882440515,42918707850803954107855503203832132,143087669573,143086883142,143085048135,143084982601,143087014218,43242988661935772078342186262139211,147384471885,147385389390,147386437967,147386044752,147385913681,148457951570,148461097299,275034382119877495931624929053942576189942733461198007168516071997758012745442719439786324,44867086978116139380684467528077653,44867007691916920606535985130705238,149531955543,149531693400,149533725017,150606614874,150605435227,279012968011155789068867987039117142910746382667576788908039783812903288721542986444050780,279012968011177501521311508601982177750138535643269239913513792790810669076577904904376669,42269848960903835281478738002481502,42594367514562262008261894023057759,43243404621879115461828206064210272,43567923175537542188611362084786529,42270086674409139736314939791774050,41863963074673623860926996015354211,42513000181990477314493308056506724,43893095480028267547037878207058277,44461220852975272587126889360789862,44461379309302662587322272380752231,25963197756440607443559670334099816,40242836246231619887554211526119785,201927866367656953042726827813320962244085943209030747396495308543539181856161083364741482,26936753373896771997326899487871339,1898637896799359725477287120773380180067388582544276791436243739458396244868905119371951346028,36672854840490146402280107889758573,2931508511770125558515583160686,2931520601028285667213412929904,3169281252668908119266956415345,3169281252668872081673844429170,4417277155666058993050818908532,4417277155666058993048671424885,216680227991626147812073671582868935030,4516285764802221305012859179383,4516285765982939033117443494264,4516285765982939033116906623353,4912455596463784758257938600314,3307908780684068547398021353851,3307889435804919377075756274044,3307908778618033211142551572861,3307908780684086572792720855422,2931567749578026538715247284607,2931509719957967308410813944192,3248480404358026903089242706305,3248480404358026903088705835394,2753243933792595895187973280131,4575694797429831507103957062020,4575714142308998702820923478405,4516266421989107470946063880582,3288099321908733349558586052999,3288099321908679299764377227656,3684259481425906158219733635465,4575714142308998702819847901578,4912455596463820795851050586507,4912437462133768681051288768908,4971874301383395579727426818445,4714346501600092891192249684366,3406956072347351475513652416911,2733473164185317266431576445328,3169281252668908119269104423313,3307908780684086572791647113618,2674006099871630507778622296467,2931567749577900431328611144084,2931567749578026538715785073045,2931567749578026538715784155542,2931567748397308810611199840663,3248480404358026903089244672408,3248461060364195340917863092633,3248480403177309174984658391450,4496476307207549781085215986075,4476666848432160529054062219676,24014927634359034497631122274652574,28559851265248772635984480359682463,220665883688486002845391156710414389664,40242836246231324739633639013781921,3307929330356966659838521577890,220668399459958907385740074008964403619,2931530272877618485211369181604,36997502145959059064354061806735782,25962752096817538851015082238054823,28559851265248772581947881634042280,65898404878069270929226076375317738275427929381765685335960812624972661136994408406722930980845719977,1287202962678927056298359362745851655836206944544625066,4549711394572603867728902718383357571207631276,26611551472501989533895802172477869,35374939035030261663501614721929647,26936753373896771997313703469289905,3211666669366701461346791100682493295813824947,233962301564954213651403246153889747381,354244615838900883189965544579389297079,265862394982955378107340423002442961336,265862476172014914599450145013847560633,34238985495089327314007140776120762,285803330275256584802972368094839116219,10544766670267242386942714080437423178983288814222006817212,372203474579307724337596985681841820096,1484762178059136712309388905867018780776934723655471554,40242836246231324307301269732037059,212690516020836410021178806148493480388,18290419860119582554581718187663364730596045541792202689816921144826394529934473037501450230174149,3746884554131760994724474461358798584930210247,233962301564954213651421258353375973833,3961659608259324773984574411210,273045089174244684062018629538025112404622032470892747409868998883472784038675328818483659,2232717268081018566577594136037920662027200480633638404204839446559741426415748400244473991629,106066052055253374378616006709090222466923001871917217854329295,279012968011162123767883216515786962485827506280460920019154566606190698002825729324880340,285799435537612702230394078295844393429,110356576607101797108096341828201692331500465590742,2880193821469335973430541766318724724396503,65898538450601264773833073389765560014190033634503699261144660386801391583226024671533050812259111386,25962752021863695313050305719439835,233962301564917944105729211220783796703,233962301564917945138891016528707686880,233962301564917945138872997732151693793,26936109651121710621469840138179043,26611551471292768566375994720817636,26611383109028836191610010159288806,28559851265248772599960081387229672,30994037667163149499325408216027625,24015403015424558907461287151800810,4728248030571272513877362856824835262816522732,1916619174419807806578237947275339799302637,34888101768912445249923409650323950,233962301257902770176704795057203450351,12358966026938541789860325809543446170778965261523203789297,196734749796073853808509927370574139892,24015403003335005581428613681811957,24989711445502495691966087917867510,337644682622694467902191211262225814008,65898605200197132070177594959008631982670494873251267536200961926082439025981567814978794802494837242,233962301564954213651331188558778077691,212690516010896621932289288684243522044,372204042546194121397460360335843201534,25962752021863400093087530986476031]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1703117709196213288780008328201699011368640239242216695880219194281117492430903992195378968783296910390569561793771388403600964122358513677999672539211792434393841500683029757375754523315153815123353044157926282239173765937852242786469632795820181264852428359488637985129424733926434615877480121156303869898156308915378252852139350238687196178242079122047788035684176180285785418485797931011637223940204964775870675017741593290984058912302731357992025459140676175458856050932250344176729736927014787897871605047309908678641573248133203128859432215402915685576339928762864873692567545341455948138733861032126775479674036820372171392663193106908323044861945783390768588710766998384795277969926172457415494239198014112435856508959749965882369945001089253904082468365843229143142509770604066732615154546191767198516668041462924375531252653194564180432227844373640593574449362329800287651480706362244572816794050102266943147377700658641766950991041032199959673406741320438605511863005100203268250146007504291634463032988043291316495634394593514246723119444960106396549142239493470859230827448960122100260620498012867660237946737005746024883926691537788431477785977583141795549224558816980096316103915436316958406906192700592118995013694798916547421123046426007976894373491643146529238160209144318566876409646114118014384937994006772206540016026463031976352368875960477105894097974527889728998387311498134318729321344525092638087737736307321619690747249510781926754308984736857337625616674059437992589089602531727991425405147141353724311894796345718525821295173132928284391160552742792755679906465743904029417053010627624326422603407840446771819841760234039612757167229422860770558787106248520790389932565885814018937474367465957764515544841085215385322654414223768308529933268525021868568439225313043989386649363706948667234151398382995964679121916984917671713221650464510452680159649644969974137861399248438943324376721276610996861979124914321019920303647088965168441176604577054362450680573718835562223280232690651871269997505431094903726378579047583265285895841766862940494843036162420155854860416876975536937937656895416211363066083288463363113983586060772540062713103216115946192936809239742839640698808731968559586207448065972486782189241384815503302137705001866534142928818970387396719060847228226791674501322582145755836962313294465888001202771921664552969586877965482916219072910047985782024764241417716430267292369271367248993463403722393099107592627014768595621291414497159358116358954363312810094296019927932456267443878751234221773181112230154887666957744886002572504201572926128295018721086880339887753153051505746520608058204963266625580561320149756717699021805612702299768618998892240632718644369511695326232702875976965585027625143537255725562862269054068833195817875596545019843475261376801294994557625192833842640398706247697149542241627101725963860596920121493707112356939215153137165633816869737330550538777326532967298046584437330895990146223012066188231232118999712629672692963211464185607625510162833392912593352378732289254276448369835935253129721534043679593551661124530140637547194914007372698793994937349270802380832727806134775274757302225784591277827032536499686378583656704511730317798725537415664618574384431719552640304705541056138395786281471926923814879054961813752671750144701787490327788149919353093481390456941810539832480604287821128416926457471469435813901347250316845636348875928515958413611049482451956618677360921066013770978774933206232676738927721042284613582865550938124452376806609881899725233790618365981420548606915756267886952435685396486853109572888304028386453012578980661504925193924815440399851496935931278161083918994131634519832326686277028339492205631814833606730832206936333392032826987440148002958418098692360467270751422254558661761070646822205955630376287977094411615060285675742141103792270646509339125697369829105213245469837787144669716292783756647668364862010530436012024662131425539820924895240905200563535522014103284603622536026272964368589199786227446729403471636311580199201446759603929029035805217999861560213927116737282712241725352239619816310881272018936366477373915556883859440116993992875246081463703307214)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [233962301564917945138891016524679582209,40891843652660117640549271938535940,265862476172013705378482625205320028677,233962301564954213651421275947709501965,337644682622694467901488632115015619086,2931567749430452586125570871824,2236785370515456915998323742594544372076921992300355343504829291039989334319032021100501144084,25962752021863252519134941309997591,1742442458414731581779862038066639269794333,2931530272730134617810258924065,334986226591506925170187438473491517986,218001099495982104173155836724024447524,27098388734991847698855393933857323,334986226591506925170187436274468262444,2931567750906282192812317610541,265862475864986437616253205729169936943,13471261792859106092296916727057369904702591536,3248480404210543035688134414897,1742442458415276322546730454003616658526776,334986226591469448026535107444248154681,1742442458415276285070030045950112242635326,1916619174419807806577795081300183672394303,348928272010818129802198241841128772162,40242836246231324307301269463536197,334986226591506929154738201590283113034,334986226591503298392206174830169166411,3049094187148236516265884678856758157972044,334985983202585639082281626363433325133,40242806545342526317200218160271951,334985658654310537019091836544430641744,40242806545342526317202417183527506,204715715527663444600999124053932511828,2814859607345103689718300023759741516878430,271182714529760371142857923549102608992,271182714529760371142984030935738749538,1030085803425866628615685378661,24015403025094932410672598896251495,2548201201415269033775605398062415485735528,52093929536524157817452,269076216753430116732229955989862474842334326658585948725709706519215392574579684663890541,138253991962742876746046859520825102959,33330699362089642256226000984052159769231201774855144532865227352648567775512721363569,353588683574009687255113186076496532085,539839733161641042655390993360122732104798432170003199530769734156626555856769446609383967844548259615353,234617179610039283159018800368784085630,334986226591506924726925142144591860352,271182714559505990934475874395163988610,34059200196676941103675721867467643236623435040181093691392011813572609410361094574724,354245183993966258135752028319805182598,289791500535351403848500148974770360968,41297402677987046171928926058320522,334986226591504507170451836862151266955,26449272401930184010181749831209612,28559851264039846780347651235779214,289791500574969112473386972039515607697,289791500574969112473386983034631885458,289791500535351403996074101564446773908,79197344405,615378959296248039395660445,40242836255903469112283620210807455,2765985240045132897769147393483157471629984,285803329829580036330057194135986016930,36997502145959058812132676432302755,334986226591504509679803576414528869028,40242836260739172444772137492320933,25962752096817538851017280993006247,353584951521513355536728045205090013866,22124680549787531966599505094049096421189522093,25962752096817538850997489246409391,27098557110553816461373319265325747,24016086405474498940258565040116405,24015403015424706445376282910921400,1287202962679106736687261877917840783126101621098418880,212690516020836410021160769758677701316,24015095995414188626730668753359560,4152127990820226573958276153550868164364326363594021326639509989855946,350936555684355638941192705867319153359,27098557110553226165562959485932240,40891843652658051298895665718629075,212690516020836410021178788556307436246,35537247862103076625400500556862170,22124680539817591831485038769703506774580433627,25962752096817538760938691644265181,271182714549567412066571908728794911455,36997412994933269685059215350305504,351586159847331051444157930458828608225,38032207387578941901826903192647384625693253116756337915760248679923546132783417256564548847533283542014370779876,227315350279731086245170045999448265446,2703962104782417766923493151471,162184233775764140360870569237741703921,312388782488263136675976098898378429171,334986226591504511303098972332470571764,2765985240045063544105643363012635304301301,233962301564954213651295159763369726710,233962301564954213651421278145392120568,329669314608361220295884897078341964537,22124680549787531966617639276617321827729314554,334986226591490000208748862462601466619,24015403025095965428340726094664445,4912455596463820795849171538687,271179956122054274515806374113321947907,289791906470754029510015972627910890244,8044238876717440298977792526283903598074698410860069010737403884884358048949512744961295285752581,40891873363221060201375107441267463,271179793743935201530920368754333061896,40242836246230734389795478748697355,40891873363221060489669272447750925,334986226631124635566015729183552705294,289792230989302851790598324310127547152,233962301564917944991317063940371911442,2177923469780758495919401224712934495097623,27748455833809861944499745350947609,3169243775968373949579543352094,24015403025097441311990608369849119,6794624082069071378408971651600285636096213562630155426063444928631588,334986226631124636893911086512998191909,265862394982954168886372903193915429670,4912451970867007538901256016681,265865153450081387399248813215248290604,4912447133983083493446827643694,271182714549567412066698020513477563184,22124517209599111930889837118966118070140539701,227315350279731087573335619306535981878,34888101777375073651259213396513591,55661182876506036890938361972925225726295194144375898094568521934838698810,27098557110554702031189645816435515,265862475835275876673440246468148990782,33103002145452433817909320525550400,271180036974392908297564157524103140161,33103021987555305858152680596968259,271179956003212031039557772898600751940,28559851227771334232054041977852741,2931723702337012479975854707526,285803573386873259675482277098955412300,35537218121317955232211248051065678,10128663332046335552763967886434834400731439713425807289055588942465871327259561889386889146291477475939324758,271180037271470711399096540311254209370,500290810880774775466342710588789254653887705383304728398716753615050116961117,36997581374121425610610668426498910,26936109651121710621469832621757288,233962301564954213651421278147269628788,271182714549567408672370972777689912184,218000937236705274664644539967198204793,54885935991879729565980637201564238005068306240424308974180283379081810810,231767321386640591488926650485031760262132395330111913017119597101854272273994057419330427,4179584210807202645549156242300,23853123972658047252902510973784957,21905457970150020451226353882207102,36835133924361464179372770690438015,26936753379942138965160792841163650,3169281252668745956693143196548,2931508511770089520916028691333,23853846944154740722340325673243526,25962752096817538851015081432748936,5199430377267353556949168984969,5159845313771883211573554451338,5427395123654208079483262866315,5159816296010221388152397009805,5318272621038750063339484910478,5278658539781617894542712935311,28559851265248772473837299709252496,3248480405686318590380841636753,28559851265248772509870494774727570,4575714142308980675212971578259,197398795817199366765743537970797974420,197398795817201784617382716648928154517,65898605212424321646267711778579931153687352288366303204895928141597549649104099432202432065837994902,265862475855098635551324661907005346711,8044238882686108493358334507172725249884778651702818649661304256813936040204389399486767236387738,14274088619335996136739946431877354068587582363,1236409098150187445405757798637064746183037074995375982019027049154268262556876398605086095398508014867357,32886730854124797821054468377034102546341315056542,181245383025747839290583665398798318501103398196127,153389001314286423283400926736145008109939150375142968732727119121573336430876409049004411408897020832,1676260544721728074391595157167801099542558120644514722,4745496987223230551831852147058632899585438912133537186386656543183779,395348045815486777999714480731295699326571544931810542011296679330101439763365,330041766593454182076879782,26773830569670458164952863059579815,44867176101329992963947234995573672,4728297049178066305686955455784187424462181289,247184280880942111049845896412049321772169082786060733385537432645772520253461248973738922,1742442454764274234044086929946928127185835,862311481966456641026256861575338835238032302225819112693119128492,135576196013,11419359170177820790388746603412444163606320048,233962301257901561250759077438902244274,197410560486361486726360963521262687162,25962752096817538832985289760183228,231767867769689888777541119035624564210118522284124407464207891806757788755826050752844733,350926495242691863256592653627729187775,43893095500583696027472894103884737,3169280043742926342063968490436,135573312453,24989711405600417246976269611570120,388070205934956382462776267,33103021952493062383989320865027021,43893184654028370315877685861258190,271180036964461581656322210144965104592,22554891214652225171886366141912017,36997412993723163165631924591137746,9927175891758242965189976882981664696669031283337946207521681082020365164015054517736921037916710391662777301,2204192794894045853068339105687937453155774049792879489262502235881531031239806582279191139286,218001829732062149387475325835924345815,221990000635886997492072603123213341660,334986226631124635565961692585094026205,40242806545342526425350395924059102,218001829662727834747757170540064904159,271179956122054274810954279288916677601,8632008733587092212050453876761567855357789432715849143267,2177945404801116451703865372547618703938532,4714346501600092891179362194405,36672854840491326939714692990800870,36672854840489556052283616873845735,26936753379942138965162995085644776,1053712003611705592288799963523620009300319538963026921,8044255183450860473186537036762686064960954467650484667920486260358250026427009848221461887325162,36673023200336669751432079271695339,2765985240045063563446242651354296838132716,12176773166748799625150492976980727700895405039,271180037271499725618767271620237857776,4516285765540217175348414256114,26936436480592036955133001238615027,271179956122074826550266030353585804276,23853123972658047252902511779091445,271179956122054274811332581657615799286,960911027232220818239393647272359377425656651473589242,329668097554835392978500526735466337275,40242687687381390649757184340431869,4516285765835365080527230211071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2821577745868915190030324998372179226265905926564069287123821609817578016559579745427432800156890280106297540166999314983577985437268159728186551354948266702086583624230062923801699591818368756522697900454711595772858315948008726381015558626527698612954676467627901943440015473325026751824329595496738832720500717093333524663701627211502465605982728803270074397290781429035587672644425736885616327503404082274427172441298471987718071221658594749579517810810132825347728248631276179782439182103750069459192743113499820434454921183938878438345741882451601395247813893558766854829706371017542137947580893947115760874169555085674174463492020651030211486091557217827380977223337315111012699606050365764722996345767772176777091717817016462408798047558914978249818221642104003442814457130856308507070282418995507560133862202050200683402262901894082614494988939722034601755412384573239472290393955908375250734485256324774335840378426606022606918050613815807276434313197834561355568061498414106776074384008379086485079758268507923741151352355060624927115223365733583324242617202702078191964412126723038584874520080038341272408052725305506078463965570235391327144924732159362474607702940359687111362919744789837120991033922604883809962459936310370438922798518705030528354123605015356942284260396914372180730445718455563940960951049103952679314455888997538345287900804673750859750916906651589334965851144151679923698679444914287755048738637847195619398380024082912464078072543257069859802588484235423394019214793875206907873646657549007117294324063383927675139391852425282286193908198075740932758786060304280734471745976306506773812112472725625592116902492869824401841233595470098944354878857725013124652512749929499790074694505258029338496151210509298240995356440748262516556459268667421572530929144970992581120168065859850519410197161414269942541144391934187606621614170626067012779698837678284579498662363974118530639359082975882311020352388162055314341737615083039966778412797609067349767040160831128689346875437152816428961646104109616442940480107353319471186988186817142626005581224950440611667335266504749051421477066044657409223637542356656679844970974250228503076516509156954013553969905524321940455793366757247422369655048632091194156548752235508895287526807803453281834013297084528695483073348821302243351891771702430153541652911859090138973226851755110130373418427507348599870520035827230716676965942319648500622109087510019239855925545081521118826098162221133170309583762576588747742336525035032519928835059604323568637297799317537018392520422244518488241717456195648888737920747503569884086573521548086459262037137773705640252372246325779438373526921308389805300487315575347492740506286084832896800737267652818693821772368363896556819399070021198677241032313435749534893096620083932948014852849502427213682174310372450134270386116387277127755692725884606949777324366516372181561381605518259771290450365595399062440624472534841408602598444276386007329323700397101742762042827207714831237698750665308703803854209728110492738564322347400165988387757372577446272607920243276465247827664306143847776868767029745521248034920913734924458970440534956703484815798887060226501830195969008000904800640091828853273312557988274227984371368291423790803987472521147310751826609063699210382891189342617668683550259495902954327948276777387977148178098970935091932359686790689722466681811975620498244169659415377219035218382813911710689570721706981751369627601204362851065678858595281093561958209301807867744540852138675961913586198802687390092155369650148705433969780819233334728988957720957931638285071989941297845423660512491537639572400501393299261974295901645284931336510303201599423642860291836701500103794347361117949986054433853620303097013632017280227173147621441289373447360853748774282453928682596472475315216435366521303249116494184973647890669152193604960623223177271451495979571145487511287635187574308917379210682368701593044474714655307293001853770488926291810060332570371163082)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [354247131343001714000621606652441072641,2901992500205506567318049298394829180703746,26611551483382469574447648922145796,26611551472501989533882590584607749,23773814068625296102186661914524421141567902734,253903156569400520698473744106467857427,33103358707245695955364507380618260,9927157973800305510155758476716028984619761907024832361208628105746738535912715440458189543752336134973690903,40891873363220765341770689896256537,4642603440592796584857037585744836933252532967458736877618884395349697567821596378712294411855903976728564769,2373971310124390039708249346692825772102692,40288013329350044783653,273045089174244684062018629538025112404622032470892747409868998883472784038675328818484263,2253081658326036455719343192195366442239800545160063669523041571381562071389005471775395157032,43161977915334437496500294198072362,36997254528935653899748888864330795,33103031856013376667031489993217068,2232717268081003729805902880511976926536790951762270266834772109622075448026469062513202566189,1600754057191850363045996422683002922964014,289791500822561956476607513468725761071,27748455873707955892749851991151665,36749247195018736309299,47371563053654512604214,2941454345225658593522458629176,370207522650437814187655836135850775609,117293223019939310667490138593108784160215018869818,271179956003210821818590253090073220159,33103031854804450847416890883314752,2248360270018290800717692245059,33103031852386599208192030580413509,253903155390880393044806534466239173705,8044238876717440298977792526283903598074845536421591221259179170727215844310647029221950455813194,227315350279731087573335632499870209104,8438462922218652144573797151904849,133427598420,5476950207681667727348360909909,2416733410593332912086616511575,30173862412224378534141604693418841459357977384438347145399140751533427529703322293336,3288099322646693184499247092825,40891873363216485354799449295819866,5358054767337447548324912796763,28559851265248772581945684219925596,34888131550802225155689387042215005,1377628530141741922458847816483072544347230,1486422505706640579242003248976725815694431,18724243324497854404712027189470826185295306442277463451533830905980169314169768826135961785603168,4549891071638355204385110300131858758770988129,1053712003611705592291315170503120633263531596153525346,105258708695825956097131514980273238888610954925605628286407780,370018526294823860250808327760645219483668735786201668627665332828370442654821,16876707997218406375844691342529638,16876708003264511321536722106848359,1053712003611705592289367989842019877606408576895554664,3496035769004165794889140900973,220665883638975654828929671084488692846,220665883629064880959728941110247461999,1676260544721728074391595157166590254937294052482651249,980554908393378670689491457140,167499928180405556846685500115184260214,3496198979155406643385023730809,167497494330895010509609956180260983932,271844407573464186166708255270979114110,136925250427841938644420574668698064001,388070943804739122054141058,279013696637999310548005957030778906763210970035828667396282154095120298215749592738960516,26773830569671196034715811441644677,1113219035534318485149395693044859363275242907287474011382387923036690907379162570951982794311193338844299,37484279964356260222626800415052941,24503517952928574582014416838399118,1796763348301050979183616621874892530357393,22392612131991309025996220290667667,10221041600655681766636166097403647428179981780802618399748234152012319476473247534575619069421411603288167572,4516285765835347066117178299541,330332467688374718072334730655377560726,141577710989310064100982176452918482075,30173862412222832515970356451632001656114605797150001260069400819177086908953178936476,63579335717406743266675053165328803386976068801693,24015393153007870083274670648595615,28559851265248772635991076624143521,1677031139817756985902503183017230333514914,33103031856012343342865699922678948,14318020388172696730525442357800960131483145385,3288099321908715335158465959083,12947516120026046677077149256520357755266402762425876419756,21905626349338176376777806958400685,334986226631124637632339300220736902318,6794624082068899688024753666735433501049681583687819186017691314689199,233962301555014424824607952337401550000,40891843652659379212262995627087025,212690516020836410021160787351937488050,1229729234036092539407443079567774652048115411866350057703258799973358744227801682287211611397538338837698,212686783750385253642010752775200609477,128626952999618272787523561836642186912851334894793,3169243775968500065764688532683,220665883638958728981813157163832841421,3307908780684068553995091121358,204715715527662235232439632857025090767,337644682622688420911063197948195542224,25962742157029449853411226125112529,3248459852176353591022632309971,3169243775968500050368572724438,271179793743935201531046476143653557463,333656836316633305817552518644018418904,364228998753262976376489969407509435610,2373975297808347677849115158994580443403484,271182714549602470915340732974861391069,101244649692680533718027787256018990484492120471460200922092767,65898404926958135089769408369155606946386527364502343692631706386070634971526028232443978720410866912,233962301564917945434092967101806712033,233962301564917944548541147577282630882,28559851265248772581945682073785572,25962752060549764190503218990453990,14274088583446272422310104908606044775914968297,3248480404210452950499029423339,555406624712464991541471901739480915219694,3050580465614672569824460444913,233962301555014424086594065402703123698,27098319412768532356438579984405748,26936753373896624423361113792877814,44945903644966468406768773568964820125790593193208,2341300876746955265890076960502016124556538,33103358709663842742498945082856699,25962742157029449979516414812230908,27098557082746899278730761104463102,196734181541973276900448600354816365824,92085710267900554552215074307901727699781731489028,36186334459216355199008117359482117,4912455596463658589289255048459,3308064747610334083452219364620,1484751216127785373920747068845963134423286490103026959,24015016766041863045010915011597584,112543654968936352920353586962009383450412436821266,36186334530543126292360011998663957,32453915510861569230414072198468887,1372133491951551512356750069501751251178776,6179767395019438165944872238908587008002827303529164313892,28559851265248772509883690526348717,227992291880202064275118065661844297500777558585469370815955197762771559912878,22480545124196707476006143777517048165564028336,895994146984781292600879385652422597998049686854791142100475971687744536855412519561151707469046670792138,68906442106218686241262812502701882338841065797764756544209180350790465106651277854786703714030818790,29064809682960930905464573468742715446480708159250137944410689662024044344144750572522789297333195147871128513106602689449394124713962552057115795323735117104278996647592171007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3862976826504384606276932568927306808778102962807062090980651372475295066052282447191342772542181734578951583844198197496128537414107692299162975593518704813494128543900397351538733114004801375041444054256364099770220027251791358152020079274944154990255742528570993120609181097484880070971657973340067628546007367386825124950009227448845685420030647566024258674910265020518922740569189755795898004283144415699765208794201695276487812908930550977701030562783340426768399819403590441885943797748197653603801377974997966496935532646260053572665174524306005637816811961117106727074046100511797643147394626080781450250267178747838773001369991304736706574604414155251745949516703439771364883271684325464810587583930751678160969193803201149952862853345407395347921291322865922501186617295151024609289216945753975377107511516972907749966698964289062657783566527258782642583001987031982736997448296417293005667654953393175982447383424464503767077715052536793274146007184331086024226471638424273505050992108186171927861168273633773531122672718522738292040216737445521709177963464932463234839972328685526219605132206101244648087232782469810883611919961724833115288617108630909890851149462737165133018741060609755748673743088782328738608885570962533463220853784028159665050732438134232553394498573389044570867081525282306052273764153416642709619499369649765490251991483977302987243203543440462763972886798105950226017292048508394296069286071053591506050511908628322875115565928791990671644255962019271963634460929112373221519270295514642997505434091784059867853527567300373835510865848283658418956095894980597963245928221965817643480029556536376937505021778076299923266109296802935364085350763013728332879537995135305872551687755024838210347873051424799041433516387652870023938800684088357474175070597534308399110272110176711598645054598151832444575300353010971427098749928455029120021694796236681328786499166905366471833448716250471056008535038878590168925651400126890264468161128234829729793441152407002718033784371604960567803688221522158001075828135157945315559111330223733286121682523268326249356601179389594768195339104279035850822914812551684817685676937205946539592687110810434667411088904100794700913692912389196358476089496449318858370704205061956365589040105174052386069740098682089887847261791759005745227112838262454381982912953692536237124071957128012349944616076493546497535228659169802474552467016847279581484293403700235862426463759332955852599333285459021651393822806802746436423559801502216363427402957500605653867809602988690366332016109373944672863017023457280831185602898278055982041885096626761504111365663842606317276840023138320099919425267719180849796158253326547299598969044350365566111423042104379553639000257286368544198630805524527522740937790835560386568925195541399669041721441030057975392579684645978450104747805351171305934761401598064732579488569077575884062486509944542591304962665601783106898509276728999981487526561369734878944082917982440446773073753634631627276288995883916813143735316917464416840358424595572713529968553800523763839924521307389168189636089378104297906701545712880928748165571478959221862048565149421414612002862043135476833079746529319730277633692693893326055209267909952417638994496538856833744157385009890076174261493376931579860563759924115493979208561875737447784441765865799817826234391702818121304211882414320378381139379834998578175873783027666738574119757414448608814330977397096849615270744099393003723780695868327214)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226591503298392764623382986364441,34059200196674290657820799199110979359222104339499696853334657006300656882464674551323,4624250972175458402675037841870961691520997064984219633875922346046614834482362095811659436758673003610117699,28559851227771629343926026264123127,414717170080832536696928443218442724741036193968038792890252269363,233962301564954213651403263746077136752,68906775886785624505074354668513703358941311152907043162298636940860291858361871641298593385772324813,1053712003611705592291315101163970437967107513019307989,68906775886785624505103997443358456304969745325069267266709074056934695842755972782804619146960148461,75762626883008736578830132831983368289903645578953734579919251659425247368054402287205972454436080224120116877311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7431966453027789078175735256389747273397523711020200777176661822808655554112010750649798279911176876702811605765651542641278821394186025298217601932734131257097899876879104780103774193495681888847028390622442108070961529035380055939880333519281736077436859345093296182257164212660599138857916580420269668680625618729625707179500915525038135980388675432204762675700905139701862454223684582847800622172464295939653017846696387978511388993783878401632797871092126965263221103605199801797248058205924279214500068133984551365234077505589127283884917208784504186762302524798756697991812703917771882523141568929949650039136310413199811958682229346456712188844290237459618184719153379587101277421543001829367007042029867200434992998626698579979087589850928682532010569130385460097570143058939114786750998165153942524910366740165357787937824138360111070865695988836426749684493958411287147033518409729357460632035242119132142555518998420404121744927932022324459869558535722329278322865714939989020828114084043569905970119264548580198705631883442167949670636089368745157006113469442108414336100631422477810579926247272677410042180180684615233138466225835137489065517524146337588503316703993259526976677237245606219682209494631529925035466865215917982239126370109624923251094099558674069803165970532308708739609422393476094243097450671135000272059349432905766947504933123825777100088901658186125708460581631460167403885087951241114047667354142179939137012046461277527713146750299178767785476221886527414591100224364382951778325819881737114811642501688780503706586098022833615259764168952692230194856975952586216358298203321883254188592144734606005480685744597924653424379621891168401439273074534471931531402333418898461022904732136657223703538694424610182174610234463186525471965195758665310591488149298445470963589266129199265920286895104415558880926334368513789261514311603619280992634256390966322013120560155681123415817296306948225784880306601885212228613356274873387837591828862488354378035651831871298989914910985326355511539573180434329225533218392183005963711476339839690248706163972325059532507331765561108682738078422405001782018113655127759047088867713525880297944095896232535280076839177606571634127726934564701486823046719987859381200308059099941457335149681171788673980046405195315126505652830984203365959384548943347520558284183533041815358787677450557328644530227403831382150460671239953390049672983413384269210462330298679470122957141536431510242420207696514949619617725972281241257477916407922658815845374144909090222216335789316914552056560156067604788073765415673883575238048190060054050988605816937118477992014604448658395663875096866066760836424567079473541294356610372985463025189434704785952892011081671649689088478964872467494700514866263719423903693)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891804034950016671849786357061648,289791500535351403258168309819045746829,101247101805274691656423060614903650910999014858016184626583735,14808636774567842408358476612050774619341494457,474062740426408073991514756826160555792157826744975788913144249607806827927740,8411471665867385803810420422990552043173913173581412383670767674566143462693589537811791993739510,334986226591490000060616461312054794487,220665883688493256400344882080453662968,265862394982954168886102676221156923641,5486522377953713192277177360387315661870831868,579284300198148260720368032480215871863141414602268146634802174208,2971906217717691171117753476702730781397796744031850714982573116909147485683587332,1211813463349394892714222305945569006666492646661502481593178639149742536053054887350072913016262595713285,334986226631124635123293915403310078215,10000865734341421327453703570437961753143378299742355537502371037566867977758784619292513229307224345451174153,43243572981725786817421268131944715,233962301564954213651421278145123621132,3268310416200443119517873314065,28559851227770596326262297649486106,40242766921589124326005875112581404,401546504414265233750728806486720291108759901489477426010223286562,766340221295554318121793101273396295880183535110855109,81210061213690066579469590965848241153360958539586350412423146068414050584198178504265181118509193671,81210061213690066579410289132675222517792274766753250201925888451102482102064935970368723095180646906,81210061213690066579410289132675222517792274766753250201925888451101832866882375799810280975493077503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 42122312727510670247735440593865086854463361927576721987558666125484265596197069609592508771525493562683478987847039158662972788282134016990625563001215068890299091560213950578440130112036581580967906779004949298650389921915430299991386761483552625864191088168567132827690197372329634869903045458610389652048079063604306182657089109917454707723766595663705831079130957522192137271312245807772042015591877119245571283517846377604076998679998886098656015143482746906089514529344439180852897449915998016128687397451670854549822781743994548801606975780941610037201848845437069901538192356465256957856981438794873586484052545915754334272921098432293696910740033426969330601854356450740498080296838614479178585895634661900116856932003795462297971542086244065545299740179579098865906857839226688551066517354231353465277696820559816281719051988501979743074882960842423684386850144417654867205625681561326028895277227781447234453128465497958398255622395311213493689100625705624438566401126222615716188337957144800104620154006825610046710798898185358716264611022453854879128662882923796013164791940681650949991947817348756386094856057118744557544579811029112688814960940542444502717202148814308553439351181452998023172256798310316114377307141088389356176349082509096547836149473760346587898860342359128360175130187950630042096993997764324831943238244576108583905624849048843798681159020251150821296036938139089121486639763334554208730168367969972930351248845900122934452512488955610253213645572620363000571002397849637088583407810577714934166819604366613307504483131657761636706331566016104751157933186921778300022054529121150723822738384140401885962548319423379490921941954306667287683990577406717277253549224168987692400191833778216659939514974633407833244653577759093781856130789220427939566050160004731217729746773083971641916892395627826138719970604303716339278565254465218877250911057764323189094128921228839104955142819165145266808494204696238720146527413552730140074794942469986577198572202373456080723822293082576226507144101127767850192472363328186656690097017500478562070743298775906998964472124847072218662194838942061810686713474397630210804859575972809302013907532734503036640250093177657576760474698304242079896912487390280296367382354977856292586949904575241396235346235366086048262219050918151136611590984635342576991530829320390427230383209465079423914746297377062903532644622662350126780644552855982447517001751952726683364076390802616095702961523670566895351204863129312596553186596288656470122531903620721802564851455262006022763407151328053912527000741600500447583928784444404558260523158888992188146879921332312946532010188785375552439533856668935854326422645107939477756633735422649028052540146241310181413198186403946234020966185234884314589553397784527856992012754037645597167290243467117191444074121921440)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1520696849567075645953627985939889315095010018377243153,184770561632823630474783437441361713685,10294117752358716952017468405855641188284455363276931907727445969255024977826396721564537788226056511826696729,455981712013670636916560054444586623446206311902867033032532146895469241178656,334985983202591685039833437221043313185,3248480405686282557185776163362,334986226631124635565997719190605928995,37731410423493791099817995825564497374598640975989356523405316069620106933203345325258382258424670856039991712292,37731410423493791099817995825564497374598640975989355519019938682951504833261621445982530671650876881802377665061,37731410423493791099817995825564497374598640975989356523405316069620106933203345325258384677604529714997781174822,4605885061461644421364501443550353683422685666014325747486000496779798209619305561366751682674625578354711079,37731410423493791099817995825564497374598640975989356523405316069620106889645208192836317341933789484429640571432,37731410423493791099817995825564497374598640975989355519019938682951504871374576093671687714791312630974297250345,562241828791704641279846367620892783620933308839639358505903760834803745336148410298663331622451610229290,24957394933922523037668809640666807889498122316997790004433490267679405511235327645201728519386185997623080055170612571773483,37731410423493791099817995825564497374598640975989355519019938685874909564895137966028515315683090822189491001900,394057793374368285913890218997261702548172896302624932127791565435852913518821604405326746618535515505647328275044910,48102757980269566151597927123689172674337511755691520035130785373704324722911036149205853130019134835250501360175,48102757980269566151597927123689172674337401287308405277710199460588756423893012215530268328739820058099188865584,371894164888896391357016707072657464288147126391497105426095281059733115304042810874635232899949563688286472162613809,4605885061461644421364501443550353683422685666014325624880363609115589545831780191355207119857310961363950130,562241828791704641279846367620892783620933308839639373472412170017065210891780220663583892391746571704883,37731410423493791099817995825564497374598640975989356523405316069620106927758827454523366843010677137131700329012,37731410423493791099817995825564497374598640975989356523405316069620463794127182651843787986494615929256253954613,4605885061461644421364501443550353683422685666014325747486000496779798209619305561366753010894255277794761270,394057793374368285913890218997261702548171991345630456036006339358526837821937981883604314158427853378005494065633849,4605885061461644421364501443550353683422685666014325747486000496779841771744446499247221310736087614700493370,37731410423493791099817995825564497374598640975989356322538060537246322490458083782613056943149296633190887299643,4605885061461644421364501443550353683422685666014325624880363608758723172159021791257496858324776035639466556,37731410423493791099817995825564497374598640975989356523405316069620285388170911562270328316094686070656639015485,41650641809782643872930024688253532881357976756304122696365763876614383114290878551626469846692693562897679348552962532284990,26611551483382321892399853842045506,562241828791704641279846367620892783620933308839639358505903760878367864319079968143724116329954753485380,40242806545342526425341584798554693,2532112090638427278801657506901178072620060704218693224529774440233821694343489561415534186364705619360870976399391955527,10055260174329265211543118833519419817218055996000184667324533365001367627605504882983597572672123050299333192,536890065836298273059736849419746249492608887022000705581820159747766132252116815123235631333172634961981560764602953,8378056125722301948412126271296355611232741525649891762225941556873078284279633774433426041051722,74556741650555809724223410685741552834999264449665395839891292417251067331781666288298890259845704938606905367115,5871918698763374774364981338340963461222827305579639316126733332591400930651002467716097208008043974457662029,1916619171904739492078344713588810959592014,334986307721145343909444280301251205712,28559851264039846654222670534548050,233962302485981602879509991296433396308,40891873363220765035453339414567509,101247788698507841154367541994595316036013583491739690013039197,4605885061461644421364501443550353683422685666014325747486000496779798209619305561353453055828909502230534751,562244016643245064227365926775749371368098751003847711364754935681806563265476299921630123348577061280352,40891873363220617479515155763829345,981962753505546911496312564238703660481338293175110572978647813344430358018092892635165104739,362781520717491598036835141197602225242839361744599133375199233827875872053860,1747805223165612392653747998189517231200869,67798660243220823129543466655934421606,33184131783868959159153752777824871,25962742157029449907472015451134569,289791906470745566143690815281185593962,44461547699371888759146344299928171,28559851227771186676115851883584108,40891873363218994148022263297612397,289791419692917496797961727574533380719,8044238882685319224825367232562940301072574141174602233927566787018255217238509071443700210211441,204621648525601571581005268208812286973050129783410,93547390251300693359457009509170190749223076108916,829421885018176231448334187833250445959682079584752934979877214837,829421885018197189747188922313823216351112902923654479088160873078,669741501215052879916647627000404743658104,7761149374248367142910912776146210475001092730,22124517204281469781004442167215627727972866683,2177967337063046902815768285364113329625724,40891873363220765341768491141438077,1486422505706709907511571975740275187358336,37731410423493791099817995825564497374598640975989356523405316069620463794132500375162929504087639128072259738241,289792231345864642396422660470087490178,204715715824816203021845010916611594885,562244016643245064227366163917948129391666978477225009157590219178735158497351452730762171554666563869318,4745496987225780777079216646635326077150572158192298490563147717515911,253903155380965991217321119721090423433,117293223019939311397656884324568919422316065168010,334986226591503298244632217834930051723,2814864261346811340001456716493312160275084,343611360027686931152521571837562428045,2221528797671473080157210126990177970428558,70273807622374545286712462699288635261124438569153995535198276073524622223141904601531231670343146187,37484279964357293240301525219711866,4422367093513818048523836856595955321854940135111736992956031273121370921207792993607774191284851220130044804,719027515827643132966425087667839928068092934456031847156985188224016523221967135505886144266783833561989,75759195452936012136633668281432995327177210054739557746124010638123790757025397318754347799366099260112713653126,1256562698766634386003975947046517518249276814741002968266156331770280432536908858500843144229159315184519,625545331495323587900937321787575556038241165012005544860332795665136807560609279338977776141158811267997280256498570,719027515827643132966424880152132531284727223601398202936252638780818838984327849196736235418494412364688,88066000864186343800356661137207883472475207932820,18057427794031023253717809420277232923310054375728558638763923934155455428449976927462241516395415,33103002145452433817878504135170975,1807694919013887383122726193660300782640032,395289106068005613389273939000391190479580733197832501244379821613117750794156021949119730159598509867309121298078627,74556741650555809523954254215451844074130504037779315920402949007688554975170932068454410270565076826689644895140,370210200245482223465809500386049661877,7318412349646403401552789229907289141165063910085814855773753743334976217310849076838088343875065762361871953444153551171751318334369190459273119480636221004799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 302777367594949966943015160153496851230820479662239609908621490057630991766783309319517408753099708184766146895071452160388519519862256390418997791005619711934557120299786351828644368441133257746521960672701940064664719234367944388834203456612373992724413529585486552632351929893203057612885109722566922468340410596349468642720839181434058560095394282972404854895880556146830050873274081067309372023422267058159271799601965498510142567049273924157037906002102773537488744557650454459910888957984246468326442425386473256159807348850160901361737262185183757775292232063016579468031480931251740395189407677648962786266714719701546161845466209558891553414560791322026901932987525462970669380961695623739716285153924343623720121514801288925134662681039922514319078543377380462906541033231018584619253433138755246927469756332519990754828848298327177380798909627469793809471283531324688094697831798616389987007918996337588362391631382135744620645038258057387999589127243007918700113968411757427101438517663100502381215837747997586425321843794788747872214329422112760450822171858619155916731797084163006740072335868582780026766653529220417675470066746618031704406552470311921664996485126083588330172709085664971496752392046895881760539931637787972567260826487131924854055297499882431424916930706707547268638446433506759368829960207151627949007041768205740500705062079873623894065139781077950967195255499273522125097329996948947615210604426725329695526302756970981015089144118586280654546214720648313283262316480602066878027908715353126471791721101399463955092362227452163719679178765227869696809086512372534696734066614990042318782526695705704499066344892399819625173041240744585963034205910904528658934383736998224472237760026980571124607361677334268053477183867529379330007767294650514451582252090060246949980350504534683131568562299831415276696492941325366422288798106554972694116712255218850966013792203300895837291494784635819975569278493717894462005029965270121555239050414847686082607931360427219513661900212778401903221077966170946516660563342136509056938220155520934711134569100326053002217825469779923770810167741703436979188281370041588940735238461994360657398297639035844135496301458645210245572814416288982539571552975153928220876354180101060820275890469253463732903326179655059934429635034197124943345279406334978782846324121036896239490325633529730682941106015622241950160947215330258059602653293980774287720198940424993395213929527729415522609060379227225182836527583571657318311220061608298683825146683916402828587699442450818369625471837674592962018431934464005669487771604925113873952989501403756962481715250325095438230253915132116390138525881322007450765460271143071585587035127158262387846951208359322305947590294212160776624524454440350627883394858472942907981443312882145348170584028230148017247144116447862279415665113596784417199906293657677030423945965119363764490762178610480780416061920069153615888160336553425349052431124625796761253378670325860833334009573199743253346562134504450981639755148715332239085030393623507441277840835138358027254576174303982861607863767524522799836851786368988262790407360436086459250428523263584608631333377107222601447723373971715944228176572640802982408133943074775973084847865488346)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [289797748200890915284092173310083341551,719027515827643132966424880152132531284727223601398202936252638780818838984337757554819886311857857863085,37731410423493791099817995825564497374598640975989355519019938682951504871374576093671676834016106133160600903095,26527433132855353576823037656827431514483161901620173544305469992027212293760920413387713493914303064165851823975221168283090,217312732224351056501334414082449457492853290018937582790650988375368466019890200834199264598601099540484564753853120366138990079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 282457394037797956146841485958169323208655193653124329693910003410991432612549934457463485340773907530051104771062343450655261651121810423570468538594579147753010382717496163682693920464717837700008283490658441414993193836520260070183049275840561361862308654754916531222106724818273640779589878976709122804450908372572432400632392303703482513759612885877038896315237999367460430490213129606957092198623885153061800812984324574405503327094599230808578251203692358410284373667836905861408007067625946597709439813303156008177728423288911271560910084034982145955704763307105983972761978116182463426960047805289870365039729265151490366237999021485871913020637212797031043773213473834848627865375877900199054239039166997973713584087073201700893931397279386010570815597446635852995421514239009994370039414858236404077294541082010985785327321657595751025406942147286411434165577674185041393551242038192261583647622979576140680705320623245180510636985248997279279070422871833564836066636881900567089283952625150656126783055709253100247409244452872553667516224959684790158049794905218683100390789172108888014006347142509600642436552558940946798403302604058961647843836268669259997940330547208740340358322954253188617642725526377794857880300979958716749654000117369160906309900689345438300308965899643186821513282642955868425365922358162134659797199098897379612703341041314709701928323755617544194509937459371096298373242441030965186336093999363495209376474075805826092786809618183469500861117635269377201936889097863736907337225803927231965943929106496633111786200979498225746931155557977116901548376860944703534820074206642228355827212409706424799513975512367212133112577212639662675337284045961810042041860108567369819998088140208447471924624885850806518994742937349058348972297961031898181221015893846760082597285210329120127908910153375088395347600014828544149678283410213977134531029670404933458130647579600521078553868655057054976276255328618214581118294640861014117292286818366898296882554151514939078287671918400792940282409422332396818738979598114506365968842943411071089309413409559139604065755534680062130149562970456444684320505110587167155259061104378445326488685759459626039574512947876799669554941116086299304914124634103392408932011747465208306931034249398263231743312565459669708405655639117353817280696492527494469404848025832735790145806563527100713640209627685469056984351741007531865006312382022984197885728178860764621445396220752198313631077243255994893040849068899700892376150693690651497538918026962529302468828934832923948074011502819621493324827247499182781037515118395271100791335254609622876357567362035126751461617026915734072306363880237497523650632936066502606230511156248431966482591504323519456264041888745542836555424)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [836011934210665174747284829907216800550390867493126135307256110772,87771913553179093379690537127945865635342678662280054069366777194924174680704083153898466237608992438,4605885061461644421364501443550353683422685666014325747486000496779841771744608758524050524099479190026428087,180782877794034987967816578432097328824,4337670855999105849817616965613447133562818033001807106559144296728997075211705862716974923224485523775203988025299967673,16855266898738564790486605435197713249680437527174241377846863928046736033897383922900261097184958,625545331495341507226206832611772054513998009719380069054423225810335518230007657275931144498463286604552948125114097,40242836255903469112285819234066177,1236404996187223731040703649750452573208794268527641590890320545786803602251338638010459058178632429870872,4660951429520617016234467905621461556482240991298786882793286425395062091945713751215471087986420953789865811,233962301564954213651421275944488279997,89959164277962105304063039355063487000695848093173266505792547801334127679903459077121979414632046554,233962301564954213651295157563810947035,3683332813992139347967622454332190832173646425527895942486829619612292192607674334,23853213104340875800282304516038623,289791906777763158809924283651164086240,1131137813991148116081653962898531270031486111142075438259083185031765365976435470298827827374691042729954,27098388713229707026021020586581988,402582038136814802204467175,1486495614544562196038602875303413881610216,12677856786576779144407816357917431345858714669367106543596,68633035741174883940258388290446212569693838079183540144748573582063743273946434696853011946342031341,562242922884326444476371993103468918608268295197020686070696498716828120585683803500658864402140867174382,38182514110632894596992761082851013070702518200719662143842602400856147280247847727696811312862950119636962746352,40988698190134478162040254899458619846304239248644502650757858341148572742304783943291118734032448769715827810644376527413247]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17233270559543935026912789653892197822685189351391191701072107613299660608707461647021173201603559458678873622895561820772271454500773939759164784807184796933973623429842205305745732952462112573466397720905893626774089067657711622448349569201667655432497497987331747910795887329600616037823435441026886408569982762720637799299439333313082440913007191516433925440778678037856956052856736355372345026099306254814645525608087179759345916038828910710696846081428391622974318502108625948888313518421472202487355189683739323757074715372096217412719978195325774428710316243824623632073907104864122297042387781299444791662679057995155190006303929701146958023280806223336622060098063769940024416872578168187388426707388228180817439522360817417874041298945395535916461215532442366980877554399478495887676687698313017576950086524147388497826452018126698644442823635795001240032506895343787050624867467188046831633443851655034891399429338516459407089797823478850284783991278548734519983670778509640299466341482975041554079393796773487791972480084384238034495138569429703205522410881426428064768047559580915409502930590535844597814220103402465720550463593726020045512569731064109481569458208860413035792137195323244786028467615896537854287825999848680708131067430893687846540882172635997616147299985475863047562685015920902583178248145045621634113064411438306463960640620295938724199146603792989754179362204579610596597224987384305509174221568712293704524489483009711128221122830744818067498773290112293740835790984653415339462995447657671286418793521802127390236380797379268291058605144878451348378302610225444799326428852555939729117805398983111032447036569608942628660559348064851599566265943015696579515915123147583910028115513953007261248162393133704658488872271971068199040292506509743186102291378460846205095668125807526503729475863579306343127921886584103638520338945635699134599688965383716526185415504872797833963287066337866472022967074331920750857588109586220850890838188196981032246461750033836101192714427381069632557653696966785719129368169868917418795210905081281265957354707432006658473284042088461197493265144073334977486213887724392089068381186567691556928939261750940878973783543453675099368598637084984043433976632335597610640992155018911871046077364149738421506546476879921653034214731350534684735937992899345776675102918419414748281894293732602701053191191554709065146394977294448049048633828627276005638630727399535762578636526125253259168236931254402672469639281668520359138572971379162916810154985691459831845870086766697634566995219520976659054758964460278405564354646449007290876901405057299872705159475204789703543389242827232492887080606754475415856520740598016757748886945976582571170195095535094137273857834344789889640784327684115905118170351227928959717646862618492845536560616086766210754482462898121260086501043532352554734181693455928382334759172304235269024)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951429520617016234467905621461556482240991298786882793286425395062089951141570980488158485332040150523920,265862475864986437616181156932298907799,334985658634514376574805911455626174618,4422373814935562362140454117105732925007088579291773390121103334195366106397236256263163258512945099657978013,2532112091089420920575466452236992566752374729307434370126438710221546095283892090163574315009490661786075131477600870558,271179956003212031039557772901016674463,265862476172013705378626751389585907873,2608864546807909692317468619334651508568992264648818225619161730574903672429453476,87587932113982424192431601246686465689706426055898943881486501,562244016643253219333979018325583178520772367793099127451335848429836089916718987951746346924539809734822,2562385146628543877435922012493541368423997678389620508945309566666949070576285122601235353195939217363195432444845203623,562241828791704665154882950882543123772162311537244098512935235040171697842811723123689851217680655294632,625545331495330308502495943590721635041484256756630935039579567843320881933360492919243739330044873081447651081298089,68633035741174883940199088266745552013112541788485965849939217691166852100087727481642959434825179306,312791155594304672538564698790715499075195934057289948375147916029492138955337294718389966647028821985509796982399147,8378056120748887422052145131700951894668053216967702015564908151383340665308198899499152812646572,68633102547808257900849010143233800095836033609426213313277874304062680913080005209968472211650093229,68633102547808257900611867944475776527608560232128420477994377375467449037927196077920266122147504302,8378064275855500231995617913700638241332669091925291029160334971196731609377470815830384276775087,8378056124727655475592552986985591114939099845448979460631246121992150330493314780408359289987248,2562385146628543877435922012493541368423997678389620508945309566666949070576285122601235596782929705238269214960241451185,2562385146628543877435922012493541368423997678389620508937081641925128671394122715786263420459704089063908195617518756018,5084119701264729680482619010330715511061343261859825317614790271992572778095031819285120082544380239034573452735741534387,4660951429520617016234467905621461556482254476208835070954977214775862380196547543386906561031077274474094772,82372691352588657886417385614522371640818269547921166876286236696660340159983231624696572941794070470982212100277,651402597448256867372584874416581966728295142333082634891664067941333924383644248986536923979225592448865534556086454,646477346673707557471049994404064015002660174924274454058170531265803209162207097660110140697364977993764706057298103,636626845124608937667980234379028111551390240106658092391183457914741778719332795007256574133643749083563049059721400,641552095899158247569515114391546063277025207515466273224676994590272493940769946333683357415504363538663877558509753,8378064275855500231995617913700638241332669091925291029160334971196731609377470815830384276775098,38182514110632894596992761082851013070702628669102776901263173343443864618569452942586999903349031802514022965435,312791155594304672538564698790715499075195029100295472283362984212273691314440690959051143460731571490398697672515772,2562385146628543877435922012493541368423997678389620508937081641900623709613339412793060547596713229262408061830972940477,2562385146628543877435922012493541368423997678389620508942018758468628985474985755302719004724112814230002095775654453438,312791155594304672538564698790715499075195934057289948375148210289596112365108607519284822467835376996483658045038783,38182514110632894596992761082851013070702628669102776901263188309952273800826930084015188560841871833643608023232,38182514110632894596992761082851013070702518200719662143842602396836705501808906150339603759562557056492295528641,74556741650555809523954254215391135671248450004313082735814714041855979761450552708415291132760736067776982130882,15992293210585271845873871429829546726919528599043686785400610840438188168647049198950287091641906189755508154012628563540241281328455875,2562385146628543877435922012493541368423997678389620508942018758468628985474985755302719004724112814230002095775654453444,620619329150451811423303010561998242290265867338169171389941764991353816093846468301497960334813673366862069430853829,312791155594304672538564698790715499075195934057289948375147916029492138955320958506240640392536227515043162542416070,620619329150463012607837851177315391544324283047695899039694182019212929443632778792108621453761591502148537623355591,625545331495341507226206832611774422201012242999703887717305939807103199160600358748392667445094779833368927038185672,8378056120748887184909946373677383667194675919174866732067979556151465512499066851293063310057673,568963797548903444364559070510432318906523558508152695653477346849983165196089511009062339018251602862282,9101175951535637037496377816037299761988040667102723170525137023942150628265220290185107155813363613108904139,625545331495330308502495943590721574333081374702597468806394979608355049358146772539883700210907068740688738418532556,312791155594304672538564698790715499075195029100295472283362984212273691046820856881836968979079469941304962035327181,171958756320715009588879959051035368571939954535364781745869396468140564409680637114757769331120431218117992561474941563221156046,5366550819054951217551245594017549766840495045752330408073500351475727083229908621643739170679218052442766413059502219471,38182514110632894596992761082851013070702628669102776901263173343443864618570116826388431231851055285521751318736,38182514110632894596992761082851013070702628669102776901263173343443864618570117556574988840971200663844970143953,38182514110632894596992761082851013070702628669102776901263173343443864618566794243206514827783179101026446844114,4660951429520617016234467905621461556482254476208835070954977214775862380195979536877964139984752935721607379,651402597448256867372584874416581966728295142333082634891664067941333924383644248986536923979225592574975121557659860,4660951429520617016234467905621461556482240991298786882793286425395062089287014370730395522133719466213744854,620620080720792197324538453409511170761616058518126244943911381159061862840186635804036838953821657980856012757901527,1110982025422987481311977407004138079313570385452224414486174222167857646701676234750923479583656129962200,8378056124727655475592552986985591114939099845448979460631246121992150330493314780408359289987289,620620080720792197324538453409510988658639493489590555765683245575832443422373311721759709891984101088098595660472539,625545331495330308502495943590718781546445596003820971863545312331787960139383442839011800999880431702103878772302044,568963797548903444364559070510432318906523558508152695653477346849983165033830234179848975626673592574174,4660951429520617016234467905621461556482254476208835070954977214775862380196141796154793353348144513731895519,20991059121181031443955073126347090890129388981367771209253016023468226382245333175226869355988958290263792009714808442167520,171958756320715009588879959051035368571939954535364781745869396468140564409680636383828506589797175994465550813262477783830995169,38182514110632894596992761082851013070702518200719662143842602396836348673555499848350216360944901464156438372578,4660951429520617016234467905621461556482240991298786882793286425395062089951628368622853458585622996353917155,9247948663688478023650811455536534543120767392500076168223045124217110523162012460111849774527078545613758692,82372691348105340613124203801764363360727641728510725573368677404121599249794610430289502528794963590591644016869,312791155594304672538564698790715499075195029100295472282358598864822230132808105890748306326163382886475480191574246,38182514110632894596992761082851013070702628669102776901263173343443864618566794243176799429808885942605081321703,568963797548903444364559070510432318906523558508152695653477346849983165764076212910854819258191969362152,76360514098551063049584418724314850181598908634841248197298706739398646799681861474242024761381679584116694163689,3551002416366301014131610853537941400047586238137742078254113480050632873080757432903699837954341376373981280584016699626,4660951429520617016234467905621461556482240991298786882793286425395062092609597562550319904292946160711213291,568963797548903444364559070510432318906523558508152695653477346849983165033830234179111051807335274094828,5084119701264729680482619010330715013677398449191129128766308940583497711806305808217023282041284208070735681289703235821,103123193531388993433246208209045930132723753761701769622969401811724730984076949679815358487075433953480188621539012976672341117064334369331597050749166,5295942423951012310802841554158092410901792152979656327644532992129459892380695870284093682788340579024859123329997578479,173312598944808520985632286477699976839061288684636738756641991107885062082778536385294933648676717043168688021200991637009965296,38182514110632894596992761082851013070702628669102776901263173343443864618569452293520177188521285077780616290545,38182514110632894596992761082851013070702518200719662143965208033724726587741385161894265010973668951225863872754,620619329150463012607837851177313388144797094131026803823277141143672376153752169217424342226638192127585098861224179,312791155594304672538564698790715499075195029100295472283362984212273691046820856881836968979079469941304961230020853,20991059121181031443955073126347090890129388981367771209212572808440918069847214780943055377399134989332078340042638344954102,4660951429520617016234467905621461556482240991298786882793286425395105652076282489055127411965897611956822263,38182514110632894596992761082851013070702628669102776901263173343443864618567458451526499814269207509421166534904,5124738245154008168427754823846967265658467937417392969757183220745586951176680128437874306472595283454375134244974469369,6110449276795099410375591424155270042600955654702809066332590145473612525064108282194385021646871695141740794,37731410423493791099817995825564497374598640975989356523405316069620463794132499807255460601840867257548686860548,285799435537612702230394084892914163974,38182514110632894596992761082851013070702518200719662143965208033724369710472029548509357957934105070760301273352,40242836246231324289216501672091913,7358112523893965368109870508296685773242605251716112650533004641063540008821497702288279119594646839985545604,898206274916096081309020390350135872892014063214932708670675257576297418939560944939740117722853453963654,7358112523893965368112357306981905015369595367030751643015413752452624523658840689082549043670482661371126198,14808636777890912397820766294310292270042358199,3551002416366301014131610853537941400047586238137631609870998722752667563361262524808935792363632183680086494851356533223,4045165139252812777956927381657904573888469430074728156234224595569445703264352859978242446830308720134961102801896317439]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13894616933807325795308413044078778878322762810191104662736399187720635277273349387225589376806269549800272950029074306299396268586965835707746556064007335698948271748427132721283343993005382881207511177176080771460201872976643476363211926901892379280077984714703002150824726161807502601509267527694151420886638876014773473466376664598197791049263011617897096610265991008796591166867740847584697757014845887706580793031364381699753247519517948580111196790508268988047667856631427321132628519586224590406032793058867115233020497069162564297725872484619886181898266771283281198149645037034226888891550852427327150772871210298505992160587045767057937922957855461994077919144642621650453194959797172708228903506946330860761795911317013927672616324658095043710755695279386981043290785230434949282851818949771262011997401386706030562090412544623480876443705057751943885008001914616432066020246227520353489330414278525322386215254068633298996284612497703654825199183163763891482438367345569635253634251182272684709154820770189066769524401764364718452998891472738875722250811734265848945834372371670382770969350727309292865588383903342778281579457027344167798567506965600076854675247490944347562183118052969228142685385097498170491869182760533712189934041803871296862987621633131146885065465128669789880634589952664315058671831381824815768365923126242685150737639921512640874913189850170894753034283365480148388773382068404240084631428829839399847522923624146064502794354042697320045079225072175426113993034275691464794844332795080384079555329180085601882152254198137842236117954730757732262915847756642726452254563658647714464239624017262070173355492167371775659772675944987034259204011039154251933307484113095992972026103819467349926799216424954651897840986986802962233189759475855208717393364699798732904076391194007339272898122192556724283908128711258604716551215563354820151721623405213075949079408008024481593186766279563143492641419316258360776223662307403099830739188752269917677322402382877062480505588357719000085129043449966734517425191419592962544568657420701205774551803804807231824507348965758622496134791063152333198183692362401048908196614690012613159678224782620265534713603901559919912553320803105168114127302383789120294786894612531473453051864422010728227113054254722956693098896077330779134418650464343349680712238701161528804723764844137838528702462583495245170981339801841565153778694956580514106608117302785388028302170905304271213142000230350157906020058913875238405381528861094122329350311376612863386281888432833958720764036443928051383695794253295355023037672951984241481346566721200906413500835667295271917709233919801401207782509565322762996256135302171436219253187952529817176352962996050101308251524226652626794453993207076471762023791387481258573207863903353072058157327939232693042714508303005666906664107442345212860874479857714726466193009305254155043114090816219859018044130288655258560924404078906672937157717159614357467299657729446970009520884453729778128117571180516969408211804365060524346405183434936065492760362812087321753903357386647188481225021418233741220210885584462580020041308948261855894469470779214504186748329210356033714388283438573105256451596891214759834542111281515203164)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24296369238188264555360326226880989739803298699426488937908350163143012468578312059101862064863732646104846576434989152444955,109644420801009212623415559399122079288874372971212178433624483259023704672697842386133598007839531551,2562385146628543877435922012493541368423997678389620508945309566666949073134046814181571968724975924391657193235080651297,45037020432809938078524652238632967780411037419282614411774895846671409696799104048103290390275267390478146512446145888887333,1113566335065390324624477359996869101918647925690999419,562241828791704641279846367620892783620933308839639373472412170017065210891780220663583892391746303271591,233962301564954213651421260540050711210,38182514110632894597135362553134158576881082163760735885521734985597887203238237384375759853242844776893195068076,233962301555014425119827921705714098974,74648409204481021833455523765240137443223662076920779450812153556464456685507827614557387175470670765,289791500505637215537536064767609185201,4660951429520617016250880665189065018619969909472520820520429662978170892400510277860908249183878159790089158,101247788698507840752954128421044099479906993255146061271147463,160032353497712349936282669013162234757254152252866101542351609206442318842668737464830593128253927054176291887915101437109670572667162436556,20743082437575998003555477315340320795762149314713808826949431465738611825183497188969012684954447283478952738887758434640845,312791155594304672539666181190073965042926892265679723878496375879190220034951278284697443699814252006398067386459125,103942740020191228086848937153829256076945845471398944358342096595829319393153519188456211219989190705784800803933496237283954850981813892797431120241663]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2630775126645540344251534794370132627176285483836718419040914058709900715851852794431335449173965032591080636602379492728518828254514992024421607874282425524182543446784565253367969098009655213852348550357725185551635400006799538941034716206846538004095420030401720736940765608529904245594101620522300041036099439425783826870710276861115899213300557996305335935946566353615732479641273606416645555592195178205254528836633241144513858732568222513607810558309262718033581496122167107433414619303215964271075966878898469560011079881593806552907547353539913268753958890045977614093995775477231529148763858470512667219150150748462053947688670902941540221907721543120530414639204971830120938437715857775572500166062546486439681352123094693512528721820876084342012899534939168599418003597152019342889566918096316433060424658792437261157226825299927817655851386144250071598166890596530674473989695557840162862731962302278755967336365152427438478287623620163807877282538376232636679693560284119070599785704397644364275460667131389429552755782685576273633927201125856426980665855521620237331146987383684182831412849202523129467633437462199691041648333161522575584995530715609986865173378724800328409100376641557606571141282284912064893036400903832422267590835357397574479521045734302690205628218668699340929111375388058624286619999686596363035901456482079416007848918895271252122755420517992710760483166329540610557314383275449929535173455891333125386995079569769715698159129144097437258535979677628676554626996522576475528785544217176851313583966235234906295643743840568319153416175698067680600187776694266290149358039192193002010300939068917382588996045893990696805050056960735459325411610066666332178697215061322470729259648015262075225393191461649379083142227878078699369122386178230098524058873123398107402932596160148848264349320586379344453228060482696866351125624591317737043621667602020261140433205533355771085159195049303140511821781677055215725814858552640336757852596340355512601106367810566984798610737175040453339355047793519792516593877086812919410646746456164803760929338635411017167042460315687684947595023135940492589316135563827125614275765265224372345095462037786738549081898873289919260965398821674450694337443730926664714908957148453561993501881044880056894501374006549468694626234836091168599392116120825575045038246267040129860170007859954604567696641819162665599338382976836281143650967302557290510475964315674358164222206271355476579103827383813489248670709605563241894998969476782691078531817884894532682216089515207336827147235039324294852551788998697295896821949932161544809669479814905364791695628573628740509060006091111704101544344636577901636331953388947153273628212252022750744309750585329129991555934113148444800996335603668349788262260996225742191420799526317392496019419080866588662021560859730552557097959043966307592)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [568963797548903444366562581199837038405758045589907326723685261594015001513734164777942811433112648655941,19807763923187315102036414025371505119253295380494860141415877642300280257286949346046264270757420434787368866587217111223074273710154823,2562385146628543877445491935366702107500868117954932426139418798158767809741804485418521044590852826928597185285398307912,312791155594304672539732890037761764719952786191892473283082691319597125807734360363795971802599484948354907466998857,2562385146628543877436742832290212328888363215575954434846244614381142452996840340486256218276430100110364838690147116106,2562385146628543877445219363404194747026790605338568759517093439079924667986421325204223276357752047256392418492833440843,312791155594304672539732902266442824800196529929663283418673555171977479773039387306370920412581618166885759741699148,312791155594304672539699523394934911468029970428941257983014401427987347197139671735658599728691048157879658520618062,3044563282900975430826688278082819959876164362436922172476320855455080220602910842900960589350158309377648338943673107604817055949903,312791155594304672539732902266442824800196529929730689867962287351801230170852570028929212519046872722109231551063120,312791155594304672539699515240325500499915363315152444766064325147801406822065984588030469718815782857917921394533458,312791155594304672539733028563669096777233953810423960856034965994472434326137234601678291383732412088876101628175443,312791155594304672539732902266443128357039565179991534053561390789085957228542595533061720620668970193147178864714836,2562385146628543877435922012493541368423997678389620508937081641728960258311609095465335842323977782597691831152042681429,299836184763583539072083031,38182514110632894596992761082851013070702518200719662143842602400490994889258801988616736612080491075009213736272,4660951429520617016234467905621461556482254476208835070954977214775862380195979536877963402060933597403129192,19797880133432277628952412336825707,3742618363681267779375975784860445857029381224494680635760380542817717106653275502,148890899370231158118428102547416819056,2562385146628543877446585493979496254196956141310859083943391072147567102215701919472156568206768862663562969449574278519,38483182627596004589912875799873945047931006195804861132420869659283743691026485694567342024994735495685578270072,312791155594329313013574148228783473395238210161692489207524326170625700281549422295893291092514283886533980335482233,315254232085266469600699798114165119123585191705204963006270975706258425414395958713083802805492524287767240413128058,315254232085284388378622598387572435664316901399933696612792645650955071199766892813083513010479135039065915947853180,312791155741119944218111438770005720994688725341547951796241048794386485874179719444146997824536884758316568482522493,315254232085266469600699777742311989776228681851512208804803373267058971072725840474077017590830548325907587208947070,4697654129345215367372964724165815181159405514152359977341086290345439274774744402242492973506915514609411455,312791155594315872084196936137331583185979165318291416976566601848247070294576200793663544244975821721953826368497024,312791155741119943670998372167153271415939688984330568024921454721687453385765198421707593401513561125605171114648961,38182514128554680490401978732317883791253878686821024578300191474765126380475497136049521045777438395218373223810,4697654129345215379595180582172731698770079644608628943649896652341056778591587098368780772086935751709795715,568963797815958862357076375106574564008132175121439227040376859734620013876077285968751126211927207945604,38182514128554680690671135202668300955004693132173337682376769850160213950806610715933120172862407266048296461701,38483182627596004523142909074580163480976579174244820609092985582318068136177858770701224424782376288760985920904,674797087523678950302713477544053664658491534751148111923480192168472171358271075832765173071403146264365804904621449,312790554385782830527535487312208319127065477386823736997846166785806785213394139010229953705393877500109600018146700,312791155594324832430297544011500102743625154412222448059325824234496186328613524320669348875759973822240758085821837,208782880413672710917599233472299785077664671867598133459532249895678303853220716071035254185720385048410854766774189217919021817457117603250,46276480200465233181192465857259038920740010867858292358100731179214848129841072714469240611312359162804977509163265735894501,312791155741119941210241084602799408164436078931519552650819092583342687900153889631917315128622463622246354611447272,22897371948089125047646805513142778806799157062852118012657217363628167184812389983849987689968854138413451753785786080813152712496621037,11106990825108759953677503314629850215525656050,153389001314286424072750970098451845489413673674438838899454257361000854700902433550282360122973365747,4697627249673878700897802270347919920432996287680515009037659289197685096191452405194718103830375115942012406,276204473111066160698876165755060599917235770175589666142830322343666904525843061328568847354246371767684245509690382615216662015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25828846255256567142381237227608176698675093661953870107196313688981284949174638133445282286469417917234706979044062456943381056592325039081873435144773592394441725798592134407871872258197425543906529389566892279619431724245337499952254934351933422554047718985854954109237222166296192388928179523058404466426658732456168473755055539471171987450835162442623933164366372041357880142066425461771677613032160158394729924208395510354788528152419442116362177743258899022422670996498290385262164831173575911927158751582129054647560582343913340961970257233527649302101538064530358734027843140598998818299672120408009147005867384965394267967802096969215325111597963088515946525225817635792686489397722332909602341337674910437315970271079342520672671281645429990089787458268090912151428645874801172443933355156543976352797164076740194825521296309839774038367016658096936208706661200603676079603391155550297966991910448915428229396673389783739116759554811459007844951990753390418622402273134835500771847537770402327133929620560281351885628424704924686843532723100652534408895942010861616715500155165205673096966338315050740186332706589475357110187295347338916782113490670688976915442725524074478420075022906681000893357581144387065180028469683705184128356375470568510646102360582065454923211561681015730838804270089971864888347384662533303673624172652687073261851311826997695179292727205938281864352452184156650375457747445525730507130678714539118702292953013323749525834155055558096318225814281848529431350170709626119044909143328325243000147071789522028821547041012900795636952193735296087023090228091265173886565626381608175157979482897943399887555863202427043605040835596465757112619141429079734182078404202914987316046903845576113094903683132199239240238323989755242698469336364764364786890456334249114767745702996707352195779689797932104200213659763969010132115867119324426790432282326740697662516007987233862476929537208695173442342250798842565902276195408215339750562173743648400271646963628166366710370882951042862265876233231064158307425236661295636243637163694597869998785324269635611982216477492238864805656982116375784664929602148561159491189297010598590706276970346863596042433353938909284112724349284886067289811480425412929584893387403831345159395773643491846976936600240205817784947515619658034464668634216744731786016102113893196984097298743578797935168063146495414045467620041564185914431633796041741154205833510685461269834964629870417182935546693622874084758738817468924571192634240551656849060290739895021599373609386698006554679835669439327186841077686853905508534810037684221411291796313247103193250078942360287817299502168416788439569669783087528948372654916025246041874052092128230907217020879303659011425126654414590131248582886032970194555287024854989145365995879960975113607145397020577564716547565026462654731063318012074068205947857558469915551844601514106188253993326032440583186347774389808195910596494899115900000258787306113452850220716656208)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6344158338163547032628198481171469640049392113164626008221111871690233667122638521197016722732387116302013637828851498996442358910999925842648344119,2475387919104217491590180781841456584458844059147304133459265804322522654597817919,4660951431708335020801022794472395207872224317549803642241523578452776143707675527748132064057854273429546693,568963797548903444366198330782544714204960646482377916928689810311692060333853365420146906497161506170576,568963797548903444364559070510432318987409981130460195374561252206675702847969725931535053412955536336593,2562385146628543877436469425949614452397816647368816576371161628890699067775616969706105519986885544770142208040265426643,1390277958089111425217004305143548744355824936496594890301327240512540254075846053264260423604580422736423587211531311419550274848260431762532053,2817270712964991668628232962488230001207439631230036583818225289786128259190889341936091757058834337981655957135635862372184605435616,568963797548903444364984162724903633535635982790613217612038306037284472565034767997727639899795705931566,5084119701264729684964569151751704820591161709389643574367117799157707823938194231702952224020998478280707904483700614959,1556476960050412577033356497260769875979737293941483317,20991059129802324648728737151911129691407161512937492048471465051890502887725001398288808766504871898248536112550170996090789,316485544778919476109197378757962481027687968608681745755034214526502230678849793727219358195282730751003506224768966,238303738223597468940420350871001628255763058383457346396632658973284634593487851918674727197212236811415763354288880868978173912,173989768253721945613626376521246793798655134277310340058446689773000175133790448268826463253227778428134797054474684231160276980,994731810300770398880919947402108471917820508141629652565934668962818888034761816272786765554945451685368155800538114472665525283728101111362909134361658701752293379605132560751144994711070156799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7115397477781399565988530290755615477525641360028069609785202178442987564586587525173625794150359486475697893939119750059571769921528257777832370403444361936221261831943426221442652835607136689158125034288661381289780359388511252705082848835502571333413915385606089648821205028048745384338002186775520101690363621303077290766126065424566457282135588962160348933123172265779424464608389419624520558715242201794873244526279252341955591617674464549499770369574303852787182194383446932664924695058674531561071079340016265949943996228365910871701734537794402881195190611295591326298972531380432821137507923455564405510151397093840166640312899075816578064708746747706265921301244503335648527961927808948979141932942183885214357488333915923052471571299014875642220264731289869924521933669730229430304726722299611316460768325970335397263816493021093232664807623412667174211378698868452885133442685750504663734140911617866101461178150876741549538608665854384572010815403141970075010499361791377797791012640970398306980634736770925038729279456435762539619429655718143141296979462913239056832226553020084842164433539812548607555288029885282606419926591492384100932695919072471875638423464909433647495567665496252084681658314588485889712480200825057900051210669164634529404571405298316545254699555530165945171073259411718593849899216354356793194126898933501028320940246745534169854957914653817991484249863875321851944718456900439052008848095446211176718204009676054517513808542241513778757555085012499674968174579123666033746987733342845059447328380248900769263364208278073932669646256517811933288312476371419164261607095513725306065854230134678670496523752404481349394901796611732309291055829107128862349995827117035660389808805630897887238254704538020305728006317943689437334226156966339878709394882511616681957458975075309521753445404214492286728648647210770841190023903533655138027696384667297520103621376416495733137483645839052587953945993024958239819831680275272192640411930223094499311810115575266776465210249792072028107390431788809976508003096471341344917476674058725873337265922613019875523480511025748835021319927679401234589195658210861589686069701556909692143630788159922574089428991095010699673829855039949106847464872172009211842462837860084812794910992460944858016061744993507366241340022355031486236625326078837489030229378852273955797153203460580147547876427254193647550143142522127258068521910049387956670427326548931558242684617444150238905925989067647474485396877935212104455636374105764677567388636393852529997557387377125574002614158848473278484078456632052252484467966988178859627031071343362850722840403879110664022599048568272415336764971565319784491785616011352485452052010836108371596624550032038616601072133925841158155950413107031398579195567846679138384)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [33103031854803417739650354673100845,1916619181235539274945202200362324405004435,568963797782584064920811947553444953065867212476138324657821610760999804516285145924248057916087607601596,1355845139231492851028286828759725487434176,41650924430523040018320586780285670179482164973957243004290955785514707123752024991235482006959795309777346573462687463877069,341866253639938232563888623521258198393522591266222052500962440652725014278275986617454884460743723055177376625646277591319030222,11630828274861489636933656912168762611838034168132614630734465485833924613695172393329886576652675184356332087930027262221968980515596776,52380593884679411052993582956177972659272489107517091419760944163374069248771029462802413110625312106373952713073364424751470821383767552419713750510079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 31846653974239406983723061948100202543217446980657298787699396964098521574336118595848212887631896821559179052891397502338714848149061958010193107379768124443691767283371417387640108263619715103909571256413449703373340486331597419538112564460266751464566804563184389648101563292012418465565276823647072800120728185450871148674565188444137688831583273561555470269138822212026338150932834042930716062709728749265128980807614089773486124709489816844824197666894237213138705780032826458918502782222520077408346964123419671452337023628603170293040296285593542024965854213580071828805364837247993726673306832397827423672562624295923961715081930303953586827222764525435025691348583379758695230645684864425509431073848925205586861004705267441807299276448364362919571649707114642531742031026409106717185812593595939186258769062593317334325840069017269996703379713825925646608911408599224246039716319698650212982019948396035969235252722432627539303912054904535452631915772838690676695962287714472570982614104368019956759155289147131154103884481357167610410384455763348740665161502088129463114331742031862156302250113412451568861034442445593628687862283538259816812789605588859333954370259875870244815988372755468563088367402036458443748021896950133805904660228275089554193001837720372867936726826978990873569380020229742487946387729514193907357979816496021459266751517998265011217655776472408459162195045738484897242840346803647912823630410833415786854138462277065062818427595640652425079432668678165798504323591383653145551309969835879466908762993371974608271547439994775518139985882098805306697741102723754446915295286190406470727426157400754564484090517976268203032197497208481305926189679194231327081517635217389474903246619018591699437209996056187041722546936130929184740169473963773020739460281954916054641832753336875486317368558932425165650030599746191417330355911770996707817493906946547788796379422260911611129644340235917422951177532216089420045943989488180652161578128470003604073377595465771061860789879169408375902016822698778468290808605792959049449403684929453425484783799866814859191422859591939048751672679695571479178330249730070408581331255982777231051076882812382576755865974974609215137042093417899505257434969752331180536696798463003019697272584616121842459531151978650865071261752345572022751099238005803740079754424063969413256859913501997222942633318956559539251950897808099458263219432872379063538080423060087933408060552591770766162361168240039892787579484370579253534396896451642361711208051580414912523951843029580568233266745317817164972115566527360234329401265322663325348259642915088966502412635885866062196027391705542950783263841921218892591680131955719950639384537244863607768363452116271166950211527983411172203858246513836614846497770095566395946604428804860)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588567981377485908089661918007679018989075702233356137371441648335565515209443909224867131665231,4660951431708335020801022794220415338208311532796297750353966689287677272577419663499348473550915488540896080,568963797548903444366744706408483200506156745143672031621182987235176139593851522191355833709850636954449,153399547852144495082007112637959968276325849546322882825703491151940805856624256534414975760138513237,456862593222811006818486566517161150373621224285432091657258520834305289890648,26936753379943024444913925890681689,25453217183571199603526177195719317265873535254924740945553997454645074578540957677024756243320812452533613140332364062370650,20991059121181031443955073126347090890129388981367771209279975970135377042997569141701580453721764691241080522693772717435745,568963797548903444366744706408483200506156745143672031621182987235175474574205437660385973327375471061861,312791155594304672538631521722365045458717852462013742232807816026696663546828243371759228438627812551258330735160167,33716416793449307090425128115684730099586550047445343236386045385909128141640216883867862547708334977496425235120046513171304,20991059121182384351387627360001024403083926532043392381175837671849108250144749087118586410233874428630209360858969408645995,312791155594304672538564719162070394663856376304055868977782928743473110943183130002118187540454475264707793850051436,568963797815958862357076167590867167224766464266805582819644310291422330206543543805903017929308935138157,1390277958089111425217004305143548744355824929661336177627815903940116025339247142692284701901601531478323053713717045260250213419449940583754607,5094204152225472577235974037048832835849065732450952869359959643959496172825990122708941706202153054093356125105114164081,28559851227770596326262297650572152,38182514110632894597135362553134158576880419474785101368364681835950680621572818172348036186683346760818554415998,140912203941381378031011586011664853889,2562385146628543877436742832269840973992841248662679064440415092180673911265183811625774497401536198130629627880258251653,1841224635652541781769655898230058614450366158004077570694944863091255901007772704816190532177396352317010871466390515685452287159179,3883521957646243152544701459712600796353190008940266119097703385211763170065296302,1818554712956444250505354314526668362132399,69453588567981377485974802188802214551094781391575889592737238337979154209600058202315304232307239884,4660951429520617016256351220789572671683679114202135849761534680636974384400147897243371051490075807351679950,2562385146628543877435922012493541368423997678389620508942018557552273728301075454996208221607273365741996509869327363025,312791155594304672538564698790715499075195029100295472282961249701205289099344931681269319188731149922286945842605011,352020073320552755001359818294416270378719054973801831415899003080527451550600388743821301695444678411189762448792594764347321300,559827952420234055949909860965124415918745953205064242332579436723431876047846621348665460840763971880027143725259255495026690459064275859004003524062325717,44194838188901966632984701377093786968657325081250245474111180206775440111319512283045427042104658665848778632151,6147145254650940554561364558480103433653700694529501564312391566903803291081524039123505318496633706126617560,999812544253846132661164217584585149459031172189367257,1408686131779297358552104624546081739341332107553708292062162095920930690398294620443526798020309395316638243883080586909541692713951,562241828791704641279846367620892783620933308839639358505903760878367864319079968143281394472185724251105,2562385146628543877438656676654026109426600488249172203030844018988206888330179885884538537946802718076473516830943718391,12587664588265333239970473828942293332152557046931061096753524006143043551999581917224396535605689494651784099615501304363606410524364955198895008767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 130624857725468159891289141816098875373386343529070519679503761731645862468234823781752782189008154604566512685346213271564875086614591945526375971357079575615904845512715884287767742809202578588685109032864145837991028187538775840401507524431471467770879949202014949366878323068758769210420069300383937487278375372581347146326280161697285130004068713170992074911189987021839710350386045271351353746407050058948645697170036277145589282774104487336476469503218482827701382487726199871025752707416669186107938546421152499470561768512932101264080624645663657075964077536614875578807311091527704042966860757541878112599990997332705144466167197857851905694655981939960693098364402716872574621160149449922354231393246814281330444810673980161427793341148140686479445781405952954709318233416900367057373152839293036588385269010396693951549818198048218776947537459090140663526204561696565540591765598940094318542380371224387678363664537458573233749045271653996291786836072218157329376268773364075422851946250357668051411735822947870222210771648500910377736901900845377665749344091566163149847614658147994816509033660884148178219810624730801858305750953944952260560923002033687046465899682808024596546786637452808695196996674975586723221835920424648292709921014905385879316542074834871761037250869135009375979175385871639392825531240749792753201728994961214615309567342936536896711527344288470704173937236375537041931638580912210368176421475653106618260906092977096712640010645316534815504892013973290146353697942790427655643110161433787214964896434117953644241638401868935081781766151355737380290678217070407295571946063211415935547363059416662822523350618338943964541211847007742453542011782942601402014938857775522943453520682181789402631655828244345358739103997983384770084725720846805128577789607668783948885846461485248952318653683670557945745050646403901947916524994822611120987299097761913683718126499546707690177076937968580789371489131895016142465616877685606989672537678738567471509478973479750652908635316468500135931508111121249941193668803244656832142565980450352924043774968519032623714360204516022681953190837712784995745600953664586488579885476785409863267101245237707472381941383488843262652821659019641950600585816592258813626074892377512138201624163236520000526745836395180408639292902152658210205455859147760306753270806688683697745663649945220978320367027628233386532964124034587113822352306163494955021933385378529939503673600886171922621685428058898278776336620217792141953607131435993457868940260890738999973061111138789703476652649416226458214539604936489706933449443644490734437674190609841072068148368468035482050155188271735025417978353147955483811586952944238760479182902068649098590594224420240668616070817756849422071082627002776768930734004547395423615417390200444388418421954045658073994601681294573058815823587658675049922377706659205614530110343714577356095872937401721836980228104048757186154601980232058394309591063021698820084700739196145467865830361113741620321219951533749072593773)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221260739914243885264851308350546755247689905057782731612724810587829124234555000009558961446]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 295 s14 11264 (Replay.Compact.unpack 295 11264 6095185269686107945358925656805511397247178954560177617569616553868531412772931640049215453425833159477490225044093538551923161486670647793060559587814866666999133796311299761435944674035467906134095825029232141559416736682409093969307396614163678515941550501963428099362383119337039541197298821568756510965458901290692062975853265974778886017546589598926538373540772793322332365037347739002203351721115974176272723529928956755279410542066495842790290698075371545778259332698112683450771929449634344106011506774229919540523433921756965615739660334734048884677475242227461896060874385007404977506810851794178429485501503863978330292347452227028982670621706022470735805834558788334504226439596279052179056290386702492624423413538109714512245542815216963593161979503825233694534521867034369861866439240415219728754422102100237680696904098498162092029795922624499395965705674762967264720057788908686011871443768280457108607998090125666576920350422486280320220466659868296684372128364117045613089914890492705793604196878209396861461737606788511464472266708302560097341505616421517018211611064663033439775714049688609989986766916515747676541778028903860498378059584723365121951290890874189175991169831539697305243861874852593349766786748410596712833739888641096840402296715779441064898883627034694457221729192365301302166097044995195687126485537740215750785202954454351030273767177643987842073835838657058423690300495358570226659322504304635980863094914121864428420477189143908351266760391353629188113876884843776909887160499647974005687942986792820201497815686249411366001019962396476844854736172447775741451261578508)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253376643230821486418329105411440406861110449537032 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11558
  rw [show get s15 11558 = 32570059034764256735894276253376643230821486418329105411440406861110449537032 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253376643230821486418329105411440406861110449537032)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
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
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253376643230821486418329105411440406861110449537032 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253376643230821486418329105411440406861110449537032 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b38,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
    exact eq.mpr (j11.mpr trivial)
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b38 b48 b49 b60 b61 b62 b63 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
