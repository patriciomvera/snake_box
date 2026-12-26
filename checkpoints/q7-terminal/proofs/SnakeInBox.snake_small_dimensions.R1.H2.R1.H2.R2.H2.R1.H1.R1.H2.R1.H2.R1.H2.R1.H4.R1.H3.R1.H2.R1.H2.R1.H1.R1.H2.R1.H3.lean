import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4243725) (leaf 17043571204103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4309263) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501)))) (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 688339998553290462583100424198)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 48929945329673))) (.fork (.fork (leaf 84114317418505) (leaf 84118612418581)) (.fork (leaf 84118612484121) (.fork (leaf 84116464934921) (leaf 693273020434023940974270644232))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540137479) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 4210983) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (leaf 64325255864341)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 100609542250547)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 67624059232283) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610801321311109300254))))) (.fork (.fork (.fork (leaf 4211007) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4211015)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 117104230178899))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 4211031)))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 51133398278171)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4211039) (leaf 4342111)))) (.fork (.fork (leaf 53332690051153) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124801482776643) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 62129856913489) (leaf 62129454063665)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 66528440295481)))) (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 4235779) (.fork (leaf 74225961426947) (leaf 107211310260227)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 119310501748873)) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 4571535) (leaf 88520417992721)) (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 4456855))) (.fork (.fork (leaf 88520954929289) (leaf 101715631349909)) (.fork (leaf 88520954814489) (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4424097) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4555179)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 102816619585587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 4407735)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200551866543) (leaf 140200551833775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 128107132035269)))) (.fork (.fork (leaf 128107668906181) (leaf 128107668971721)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 1148880900271092483463989821520)) (.fork (leaf 4489681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 119311441764505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 138003542139035)))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 140202699612375) (.fork (leaf 140202699612367) (leaf 140202699579599)))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))))) (.fork (.fork (.fork (leaf 4555239) (leaf 4588007)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 140203907735727)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 141304359002363) (.fork (leaf 4465183) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002305) (.fork (leaf 1267728283010415679234809266304) (leaf 4456961)))) (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 118207231483921)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 98416558759961)))) (.fork (.fork (leaf 99516070404121) (leaf 118207768354841)) (.fork (leaf 137998977949721) (.fork (leaf 138000454344751) (leaf 138000722780211)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 98967723868206) (leaf 100067235512366)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 112163608428616)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743779) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302))))) (.fork (.fork (.fork (leaf 30938611758) (leaf 18322194484)) (.fork (leaf 20201242676) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 21 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 18322210870) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 24764661814) (leaf 25569968182))))) (.fork (.fork (.fork (leaf 26106839094) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382)))) (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (.fork (leaf 18322292800) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 1 1 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22885695552) (.fork (leaf 23691001920) (leaf 23959437376)))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 34294202432)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530819)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743811)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 18322358344) (leaf 20201406536))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 18322391116)))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26107019340) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 31609946188)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 1 1 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 31475744846)))) (.fork (.fork (leaf 31609962574) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 24764907604)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 42 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172)))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (.fork (leaf 31073140820) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 27449278550)))) (.fork (.fork (leaf 28523020374) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 38 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4243725) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4309263) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501)))) (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 688339998553290462583100424198)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 48929945329673))) (.fork (.fork (leaf 84114317418505) (leaf 84118612418581)) (.fork (leaf 84118612484121) (.fork (leaf 84116464934921) (leaf 693273020434023940974270644232))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540137479) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 4210983) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))))) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (leaf 64325255864341)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 100609542250547)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 67624059232283) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610801321311109300254))))) (.fork (.fork (.fork (leaf 4211007) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4211015)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 117104230178899))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 4211031)))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 51133398278171)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4211039) (leaf 4342111)))) (.fork (.fork (leaf 53332690051153) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124801482776643) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 62129856913489) (leaf 62129454063665)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 66528440295481)))) (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 4235779) (.fork (leaf 74225961426947) (leaf 107211310260227)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 119310501748873)) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 4571535) (leaf 88520417992721)) (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 4456855))) (.fork (.fork (leaf 88520954929289) (leaf 101715631349909)) (.fork (leaf 88520954814489) (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4424097) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4555179)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 102816619585587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 4407735)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))))) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200551866543) (leaf 140200551833775)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 128107132035269)))) (.fork (.fork (leaf 128107668906181) (leaf 128107668971721)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 1148880900271092483463989821520)) (.fork (leaf 4489681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 138003542139035)))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 140202699612375) (.fork (leaf 140202699612367) (leaf 140202699579599)))) (.fork (.fork (leaf 4563499) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))))) (.fork (.fork (.fork (leaf 4555239) (leaf 4588007)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 140203907735727)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 140204310323415) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 141304359002363) (.fork (leaf 4465183) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002305) (.fork (leaf 1267728283010415679234809266304) (leaf 4456961)))) (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 118207231483921)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 98416558759961)))) (.fork (.fork (leaf 99516070404121) (leaf 118207768354841)) (.fork (leaf 137998977949721) (.fork (leaf 138000454344751) (leaf 138000722780211)))))) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 98967723868206) (leaf 100067235512366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 112163608428616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743779) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 18322145326))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302))))) (.fork (.fork (.fork (leaf 30938611758) (leaf 18322194484)) (.fork (leaf 20201242676) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))))) (.fork (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 18322210870) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 24764661814) (leaf 25569968182))))) (.fork (.fork (.fork (leaf 26106839094) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382)))) (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (.fork (leaf 18322292800) (leaf 20335558720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22885695552) (.fork (leaf 23691001920) (leaf 23959437376)))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 34294202432)))))) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743811)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 18322358344) (leaf 20201406536))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 18322391116)))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26107019340) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 31609946188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 31475744846)))) (.fork (.fork (leaf 31609962574) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 24764907604)))))) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172)))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (.fork (leaf 31073140820) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 27449278550)))) (.fork (.fork (leaf 28523020374) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,249068825962782262550728705,31584645172782617628675,43893531317140859200334999466348549,62721974620447916003342,29856974738307892275596510602104848,249914984625695158228834904699001540634,29856974740727514964439207943508009,204715715923834479875035254791665913900,252573765135816229811806240186385731629,2795589178279578608743152335584827031729545696354209435698,43567507215594198805125342282715188,42512821916204311943080085215842358,180786690887057399296261342489443831866,252573765135816230549585931140341338172,65041907921175605201674990179909239969990794612803,30830530399283172329856185555914821,180786690887057399296261375476134842440,4536095224758256227553485590601,32886730854116157514563312765433374896712696565837,29856974738307891843248747082846289,233962301564917945434038904101108486240,204715716399240931661029344854877540477,43567269502090665129625028923592831,252573765581478272060221599536183152771,180786691055417244786286724495748370568,3169205089899514502266808701065,281811994949073091083036218040371122314,34400878286054996355003299541553293,139864739982,140940972176,145237708945,3644650234838908657026756776082,281815159004971260743622292214492958868,3644650234838908665822849798293,271179793743935201530920368754601496727,24989711405599679413259709092335769,42269670743487100654289191162679454,29856974738307892383682901658996895,139865002147,26044396704989566293319364668690597,149533528230,1110809266122141208188925383613398928855209,140938743978,3347527697054309484932488564907,146311647407,146312695984,281811264772426257750606996552715342002,307072357253233727294579514814862135478,142011240631,285803329829589708031888176537700602041,249914984625687904231177344765005566139,30507200271690417960916900147597501,28337441763843861024959,10397551317006367000822953176407099044461141174114772586691,233962301564917945434128989302559871172,212692057929625910616795628322530791638,2206991148294064896001969964121238533673771585601999573208,3169281252668872079474821173469,25962752021863400093065534578921696,249914984625692740377231669061352165601,212692057483949362586728481124206514402,3624840776063483376198047174883,265862232723678548598829126245079847141,34401264525765547754731697400451360,43162096766047774152942870219264291,24989711368122979023220606944547122,43242750948432238402841872903016757,271179793743935201531046476141237637450,30830530399284353119650688324735307,252567355894381476621443718037472710989,3149471794041146863022618120526,13484457177441865077023686512505332167251054371370638914227965976302344062101205887187586019627343,13551206772314393531921727614593940041612082913846223034331985326381586142089522839319062180991312,1731607412549244859679765107142093423039317715827564621603092194267458165379747879618977632595,265862476172014914599720371986606068052,22068687928586473165191941049422165,285803329829594543882776625237187826006,244588337056218253521992859627070984535,25962752094399687139712835882324313,314022468416411521416491157383900181295120295194953783926552025188569668851972277718681221430883114323342507388604763,312389269503778111859021455581239775581,265862395022569459364472591800288678239,265862475835286759219624245176182509921,265862232723678548598829143839681810787,32454242362093741088905258800255334,2341300877963929563555027474510490168103271,25962752089563983969351706162401642,25962752089568706389893164498194796,4679299420362882635243105253337304653790759714118386881772721247381033300706406145482679324033872195711570286,2341300878207387803441047987334787848638834,159311886139768557193303598132228179661241282105716,212692057483959033993159279775851745653,25962752089563983807211123655053686,37321971159045143031472553543995768,297767761025218769955777781656116531579,297767761025218770251015761027040022910,2221506200552036980309000792616955120718207,212686865038518680231740483573186597249,36348603640774365979220955191316867,34887794776707811614253449079099781,244597423605431251003163465779297948039,25962752089563983807211123655053705,904032306555553959086944797447808493758212629883982220,42594189297145527381072347183255951,35374632025900666463176820036080017,1377018814961397306686435673510585542567921425727230356,249914984625687903935524994637622907286,212692057483963869696599885472127685015,2269384910301549146649226764616988181151657017904631579703936753873265638335714637574990893464,44542568424457712653901311507501466,212692057483963869696491781488079016347,41945152189828673927506035142103452,2733473160643470340087429075357,204715715923870748239973569215937515935,30830976061325863755319076650914210,2693952182760441666778899550629,180789044280418483373714350468254405033,3268289863133308068728265839018,34400779250852148744550678072136108,200727545010068633427437175704557556143,2236792334680197369268931633602438130574833523605976599693758506683595537539501250276056535473,30830530399284353119650679734309299,305741587804222453912633502745214980533,2911758290802529200292499755446,3941850149484205748954369036727,3704068939758483449699226030520,265862475864968302991017218532130722234,148460835259,24502874146735860711267074377716156,4679299420362481974687117181936343219294676370516187680742868008507204895120234405336164089166678052108964288,22392612138036380899976930207601089,1481023850745307100354381416260042962178498,2191977543200838697083478177625763359096952642589098996696314866756312363658109281576238354883,1699014836927893064206514321030693844122497291321942424042368878012552089115381798679856189892,265862475865002157194043504385235358150,249914984625692740376979467476850610631,25962752089563983933327306921513417,4679299420361680979544668194026114802745007315452787113063126014031422359031282050175627178344433499117130189,1644360053834124834132871930343372253204942,2220496046869521502291236417263494653351673200100422104205220833047273701854795995462805918160,281815158995077412869076046160164295121,34401264537855543892709526683783636,42350324925871564904188193846432213,42674843479529991630971349867008470,42837340469862738669863241236419036,42999599746691952033254819246707165,5189572799381311270169442849246,42675318935560134062768136188400096,43486615319706200879726026239840737,2208273831011514564061173393964706836320112966094653492184852540392634199342814536389488972258,2191977543200838675371025828457431811031701218945326002179763416797799148944707842740021793251,2273458982254218118821763655993806937473759954691963452205209034771974400935241310987357688292,2240866406632866341441468524979256886896936460393308472195030787582304300139027923688423330277,2232718262727528418808847091393950922317982010462417721709037675743399989653376015699906302438,2249014550538204307498994656901225947606393757611745211714126799338235040051482709349373481447,2273458982254218140534216005162138485539011378335736446721760484730487615648642749823574249960,45110396607160740651623352146137577,45434994447018386152554990564086250,138791064043,138791326188,138792374765,138789753326,138790801903,138791588336,138791850481,138791981554,138792112627,138792243700,138792636917,138793161206,138793423351,41944676733798531495709248820711928,41944914447302065171209562179834361,5120248157181329974775091892730,139867361787,139866575356,42269195287456958222492404841288189,42269433000960491897992718200410622,42269928198736575439057253054943743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 810491602895466220767204612349747300590429967833874582861164736634878966337806362587355621361423561876201022833601791051031084657449704100639559976885453193866527024212284608201334663109024735403340461149026738289221187895494328392184461805506500474114666097573623787799740115790616153993781659365255008426897969885181403420629218229516652861302695983033035383829521186173366762515412254498454510067391368627545795236550720562519940404272038154337524759554792496812783130869167180075073962564073766412414978155703268522501257149692917046184632471705690561352360387752194595783296518092655889683395971883882668809526941691947993061162603269786922460150709294120748779855853411386899490872353082030221178542485899817579263486454930318810297022301541958626931838581583560310029307844036851501566152215729144315043643683454621726066966881453330011365161622405713800000781242099200368239992286601415968159870205535411289401423166083242839487546051094034371985883132282893265589282701663546437207548489146733311069152996789441074191691929878966373437563148859555170622513347790992424980523050973660791729113461110244074523424075612696634045481943589245865045548979988425836248912658226587365679545323673446534696274040559939281803397202305523281771343779968393767168765159643710111630842570658442511426932372447121364602552248382398175822092584396675906476921967010845406215939699762592739477017134332713139973034110815003106434101829979970275556930607476151595339290482804062626967165855823334654849335645666120012960116899607981277233844530737379997517230040791505847951765419329807052046972131937627253315105489591092470117313830197551789225890012723508905097436307787451161302689767088643637079494300275213545312618838839839788740992146959182826938222265408557526580339460785502911267568816707600496492938690541467244792670092006183591897337863985873857373289376226507157720718817767792175079756309359260513153026670402843513817271735132528340913029856326208407395926573347766536812661324482689676298632588155113279806168996805876535090703055726149766233053350989796674349233655159212409723741710476758501677874542926412343186411357630113105610218309213494305166312635365465418989785348882328290468695945605849574171244460457272800988414799147329470704535050743248326692322808161076573922744838853680844002895290968909203568843440619024697641847447674204621307245444733564870853699771015277011274140429168045256739960584803175891216694291008116807071094219297275153617389627636132164936227797555815378347305728256918937007720987055440281599056538300602718772992101927616832496706878107456728924765397353003980891870150924886208755795596114431825678347261425815879380909170960116794140340902835405043962954416971183824450881930052722527799322320427741403575551498817853311192728329703556787802085378635110034699239455665391586713359551337702472527097505857209944473518034733855790947374418660337696064020055596743695562606928392922587244252146650433025590884163025296998627147328882156019413053677130397882678211645474055036029627271179195730788081353804306135021710005815666174643840246388297227039953510755439352325568112611913117186226508420147095395875424055354431869602168770047375861555292538203567164167052720373181175814919483078669678128354376358158027039435811719075869180058723581853443998405174103341388847514171440273179094378249514685514457483333622823698827802381941116035653987552452929347805686959150792308290536123428152506173114661711749981775167943644502877036705312128625105744723001021559047269254614208324902511691810382469577434054089640963765756391524043154783420656989537366587486831731611922774167416858037955171193047666790553676041147270548776641323693769262)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [145237447168,145239020033,145240330754,145236660740,145237971461,145238757894,2204199759058845591888636502587888079998010029307321619683580259493925436743287862977122177543,2204199759058845613601088851756219628063261452951094614200131709452438651456689301813338739208,146312434187,146312958476,146313744909,2220496046869521480578784068095163105286421776456649109688669383088760487141394556626589356558,140937695759,140937826832,140939727377,42593713841115384949275560861864466,142011306515,142014452244,42918232394773811676058716882440725,42918707850803954107855503203832342,143087669783,143085310488,143085048345,143085179418,143087276571,143087604252,43242988661935772078342186262139421,144159969822,144158790175,144158921248,144160363041,147384472098,147385389603,147384996388,147386044965,147386569254,147387486759,147384341034,147387093547,148457951788,148458738221,148459786798,148459917871,2253088622490873257959079199109713155863245270755304089698847630278430587937607943925523714610,149531955763,149531693620,149531628087,150607008312,150605697593,150605435450,150606221883,150605369917,2285681198112225035339374330124263206440068765053959069709025877468100688733821331224458072638,2285681198112225057051826679292594754505320188697732064225577327426613903447222770060674634303,41945350216704183943947613135671872,8762595218031459531729805416698433,8762595218031459531729811590746690,42269611266746657269405941041074755,119639282215865296166928737912486236740,132931562292566370073920231939003257413,42270799756893072633023721590886982,151547569558994949788781544544769544775,43811946032154885476094455557788232,44217594224227918884573400583508553,44542112777886345611356556604084810,44866631331544772338139712624661067,45191149885203199064922868645237324,45515668438861625791706024665813581,130279110805469487187167224528493482574,130279922101853633253984182421229277775,135597158603546955172326193821592457808,43893095480028267547037878207058513,44542132587345121000604190248211026,44866651141003547727387346268787283,44461379309302662587322272380752468,44217990394058842542234905365320277,45435034065935641765066899723588182,45110515512277215038283743703011927,25963197756440607443559670334100056,1646051901543196420535117982483561055572638473067704945584468502966594734143213609275828376153,1654200045448534366689664015453361821485849965069119022745603677536814714610537455971565212250,30830976061325863755319075576123996,29856974738307892275633893191225949,32291636424574613711617968346075742,3169281252668908119266956415583,3169281252668872081673844429408,2733434475017242671953838477922,4437086614293784211702045217379,4437010451524426632295009489508,30830530399284353119650679734309477,30830530399283615339959725778702950,4952064843050818288247934423655,3763492480381300689683561189992,3644650234838872628229737812585,3941850147122770305940413682284,3307889435804919377075756274285,3307908778618033211142551573102,4674761435005335321266385850991,3466384448673483194015612342896,216680227991626147812073673799340495473,2753243933792595895187973280370,3347527697054273456135469601395,4714380351965818014969986159220,5051104882929962842485103202933,4575714142308998702820921643639,4952064843050818288247933375098,4833217762395335503453115126396,4595523601084369933855959290494,3169281252668908119269104423553,3644650234838908665829293298306,3644650234838908665829292249731,30507200271690417942902501370663558,28559851265248772635984480359682695,25962752079892577376412472009822856,36348603640773775629365205426770569,36348603640773628055414814773613194,4437085405367964597072870511243,25962752094399687139712835882324620,25962752094399687247816819930993293,34401264525766285732600836907078286,37484418610013882726389100929553039,249914984625692740377231688852561466000,244597423605431251003163463579737821841,135596834243425440452749669618531963538,571203542524619260198323754153578467131958900812107789914236416308447010125023704877332920903115907469971,1269232338501753784280145374108639786889889920920588948,35374939035030261663501614721929880,22392701337419202919728546404504217,1658274117401203320768693058094174732836216499804850704513094619066951248406713625719971680923,2341300877963929563555027906908830953804445,281815158995077412869040008558193939104,69726994937099249858080511279223786666608617934488186092903599240029666048021639875260364467121590948,353584789282056866021444330250694628006,69726994937099249858080511279223786666608617934488186092903599240029666048021639875260364467121590952,297762730957926502660739688002582123178,36347989618887069809970807240135343,163707095676245912167820605346989001079831575925428,1644360053833649465157786344317817163551413,30830976061325863755319075576910519,303081509150559687834363741892660957880,29856974740727514964384231824331451,252563705030931376126233574522846286525,2204199759058845598223335423457552418979527864285004612083302264339209363591031663172047508159,81323718504470182529737946157411123611153883767620425063850866174432210641387833256070418728678925946441996440259,354247131342993247830427383323773178565,265862395022569459364706811967606887112,157130338340923956260304210153492876997173915685578,1481023850745307100354381416260042961982155,29856974723800339718400574065513165,249914984625687902164655577960015368910,233962301564917944548451073376853660367,22474038970323070320516673907528400,37484418632984506334753980345160402,2308629782568823610469485178274284269998803,305740289611161948329642283204863234775,303081428020921273522829946884962128600,33270094733350401790422398472914945629511385059919679985238814874213241332925174551258,2814898823222011153470953464510555282019035,30830530399283615249872336041448157,305740289611161949215212099532488086239,244591987919657472651178308204752179936,2308601204166914234778217746422488242590433,249914984625687902164655582358061945570,249914984625692740377231704237939528419,25962752094399687247816819930993380,2341268975356205881830385713793776831861477,25962752094407951443202838046872294,18323802805700176900944941502235463430605630350469792494240227241526112770881404550593916351976167,1677031144686099795064038543006562897466089,25962752094399687139712835882324714,2341280274929994897358997897899396608463595,571203542524704818197160219376543777332725716652704015679399961680856525628043141857471823335548117226223,571203542524717037925673484123088771886557174135276816496932129944727160048856738932637217915854254412528,281815159004980933183323050757386932980,3211666673355196804509224523548354820213674742,2285681198112225035339374330124263206440089718603156490316149469928962699266200621944386523896,5620408538847735341439116704470729969573630714,61873882743110768079272927116355900239228074247995471080002300,2945653665003042088581688901435088437089021,297767761025218769217853953518480036606,28559851265248772599960081387229953,204715715834672574343773432228915319554,265862475865002155865607695309296112387,204715715923870747649659740058528387844,174443973988401363246565036099699655027577094983116954663274222341,36997412994932088985341109347816199,233962301564917945138945061923259388680,32453885830526723783090145503744778,34238985495089327422093531833013004,37159860451945310204367207345001230,2253088622490873257959079199109713155863266224304501510305971222739292598469987234645452165904,233962301564951795799709984695933473555,571203542524717047873595399274331272882527740790299921933719576951771772927795617600269361800385276580629,281815159004974888111430989679873495830,233962301564937288689946671139265155863,25962752021863400093087530986476315,265862476172013705378482625205320028957,751327671079381300143742187551609514912241527158018847,29856974723799896564089489206973217,281815159173344405303593612030386639650,303082807254484882779267842521732223780,303082807254493345407687254275701084965,3666789717468756055520180534594975302442822852179804280407148453794607,7405832655303098032860191660972618321080153553078332101424,27098388731364037204309181976843057,4575714142308980684023291908915,21906101777553431281220981841138484,305741587804222453913786439643521487669,168821191800840131848027118312841203506587338117944,2482843722555726864727908406820889285628729,36348613619257673547415883237823290,29856974723799453842299890167157565,249914984625692740376979487273428685630,30507200415553623602797892219966271,212690516020829156466243086382749717312,233962301564917944548577176378059789123,233962301564946960096413500785340453700,45191318289781158529746954191278918,36348613619257673547435674984420167,36997412993724048717548217946084169,303082807244587407094082820692123063114,249914984625687903935543013434178900811,30507200271690417438457553072329549,30830530399284353209722672281719630,10544766676478624438165159962418319496776630366195948196687,25962752021863252519134941309997905,134470283546630348015702813886870229444198434116437,1677031148742631301095789977472634523882327,29856974723799896564157659196330841,3049099504547007381474554782094345973371738,5716005690453829319751669583890992020991286702870328944601574228398942,204715715923878001204541381441955173216,249914984625687903935831243818115273569,204715715527663444600999124053932512098,115653221465081413850323570381831050085,22149659088920257514533937702540135,273045939292016280428336381054985123361185732995856715071532106642121451047214771162485609,29939055118297086188790693497934699,5348205652079932715718337762156,446096283949101959950209903,353583896776798888393265819896591225713,11683460271360928952060639893885812,571203542524692605430322317082078036780084212450678333700290889550647655851712048027027177114311635407733,4575694797429831498292830638966,18323802805700176849058325389854647892667914454559958267009200569121870446736821182277103996277625,52093929536524157817725,244591987919657471765212080543328801662,2204272368494217313197528533963341524141735527854157840767174591196436919249512501159843500927,571203542524733350627336701207830026461753384689839193352395854157827917101667123751415015684559049495424,271177440806128794813758718816857887617,233962301564937288689946673332917670787,265862476172049973448723401007897777028,35456068712135365089832117687948166,109803246471,291120891097433160043116039172976743304,2285681198112225057051826679292595357082560867931521388687469604227740431007631062641489122186,2814898825899734948486219871193763530478475,29938074632308680851132003371258767,343615741612568149783125404800753406865,289791500535351403996074101564446774163,180791640716103037802978328794078909333,36348603640774365979214356245156759,269408099157023010857464874322448136472502234062623641,2308629782487594929597147442570224400077722,2308629782487614741473922008970908514128795,312389269503781738784198393634795230109,285803329829580036330057194135986017183,36347989618887069809970807240135585,82526172306850385142417378624534154646550848519525587760997405295649228455651672239851274149637999001840066499493,2285681198112225041674073250993927545421586600031642062108747882313384615581565131419383403431,35537218114064400044272287634527145,7405832655303098032862185503273322958962461807224272720810,82526172306850385142417363704837062352951583858061435771606718176034263640272660306627923387960280337494790378412,271179793743946081863423007803809993645,204715715923878005484186006542571312046,200727545634048443732645679314963469232,265862394982954168886535065768265520049,571203542524765944695535001859817092072044865918120280873179821633428542788430660802472723569337875993523,281815159173355285635898075109173498805,281815159094115033863545688613008446391,281811264772427466086040704641112740793,281815889340088927395115333149443494844,46825518616197769787432616725763683218948738765823063573558922215715967937,249914984625692740376979467473628468163,29856974738307892383735677410907077,34400957516636542958292661924271046,354244615769565360657607717522465985480,36348613544293647100473243922863050,163707095801495743951940147488657074507309240292302,29856974738307892383735682780533712,676029001627744389337137482084315654144280169050656499467871471583395124536613739296400752467732814323987945105855442,33103021951285464729818228757009368,41965017434389698994899431035885241410077246356048445281603365106438443995,291121621264178891503251327662302106589,10544838494668413763817148472316243839324755123876230599648,353584464694173729691511836379152716770,353584464743682867896637870471059149795,271175493397689143943090824959410082789,1532681893699395338560822033531160058510503542790296551,2249014550538204307499767827738304055121440439153438159789174835475091016040531939804136772585,30507200271690417996945697166496747,27098388727737259745465289083917293,3644650234838872628229469377519,289791500624483086086589599843102626801,353584951580955029456525739244800513011,252563705030939839788697532302248219636,25962752089563983933305310782460917,1287211732447319390403899406894977692659990164380324857,1644360053834154618443012178489415758812155,32453885800303577860326058170487807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 208222072828707363430501332357118305714343324286429465972874729047171054763658662376041353263614163530844662361562308748755740340187900771806307898675232766616608190606707982578246679340386389773035759098347036452037881780315529503266264108382888931625985027454699031241129540361992826383604679659963595857108399268895605973731704461382604161101349354817463713640237216476771619303909718290691216011573544815456754521732743777192189880751062871336665536632909806590868344520113823797550441020418683429710421632973555502382353158194175694667325485305771834212642786028681702204044556274827061415970088296016427732828813823135061891676070315713601568302653019957184576020228727192295686902923741518037756825072852093323891453026772954241447809995869216884601001312073869924673184787608676413824037146637976045637152735097983213658080827286560160327326198502846225202202359431696014952245344074708212491258889897709742562278691308475825957095903595253367412375109840750918649728742018706629898851023111907568700000513024524404674349630902369508343948717430594462935392775993582831003669345588714727967646128200484299338847633260402137198461971888982085687998693644808451815200878616267321144394957088562227411104993503827786120266039490257977275799656554609968289223598187424825850431790833075233792731999254435003088232179585596933252329718694747475034500645177907257701249776617322201493451868029069220731537488329389579323696913880086813518353363878503819581947006942317262029837213705022072031567892636989409042585176680049723945537858188301152012146612597394204020780455947709514039790647586511581494408183360250988927404853792248827653813297347568056589657733860488658768612291117829678512869711941817892254998992099705627332279753685033496892865361264652240009751757783714786124759143732689689250867710591062540860570396872318757097670103431405500834436459906709168557783207849554953248806385278576077497490935543548959842467269046676637292513552354184144172921783579940469697908712493544883946027867472986184222941052864613608853057033098904775658711364415304812891752556176562379050800906019847913624056973474108177771323877120414256639262599933773137860287283106189914024809630487856727141292835162065523951373556073601407251218127656169582454649405904808946908377907120668865458308074872170354574333989245760694440434642820000720073664435327012608793489110500991328500180744895199547007511034284931732259592726455377785125301281658424874010144095702431283514956717177755065648561711087824167900661471308403486857122128284566026407162623750851826612698544686576852693995574324014660878543670470345177034320526244403461035905093034714953349291039369919837946816237516297261365891014897224930734373269869395389681850220196390103373008542057750589545637530297403055649992758187403274222524539489404628631077848466502466946650074595976950726895773496816868705008500456627691622516074464232764475518614007434068893420821129075642170117643252993735764267288414738338328596904876573979038786992396354939850915170512245733119391832119928691172700939352796082772983574969626175416052132100802800689378586830227560752750134964697904863592830648276922990766944037906805541012351987149098047225182988040075638966313094140172669916570942396081383123981112727470451259665636968391403889083835324591767040272551837079108406576303348789289176202007109593144929545628661247868031289814745056292362982762100974407709245733033503695070863998754133137307134640266094894029661700053005328113030055723730547420733987258631090302751466848306391867653693671239377634261561717200350720860308655524754582037549361719796089208987636872451676346952947783450916284580640309048283631937735823238649507325444000939476504444266386582870753474963081951904643968985059639334312813059932762951692740114164715017617179464498634613758346783187578159396080955772348507847874472635934133831910642628436904957312936752456032655560995174554120649084358547492898763517786287578388146614034127075243147328314335790043959740040915649721995486957228984019649939138998117327698395764095744981565253476880419508321556904189780486225719267888227078968555701398705203395230411215262217548477089537662515889448392491318564655198575258147712842196772443635498174819706998010)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [697754600885477211883748728502318361967122274891102690549785203713,281815159173344405303521543444453659650,8190643994598696187601974161605256366910374977995456975877,180789044280397931634582743388680098823,2047303554053635309039967933707229289092112,25962752079892577412450068075025425,37321971167507476194809173950993427,279013818128933720134200968032746973442391206805424887680817674364839365011365171668882453,303082807254493345260005092149665469462,348267877318712142683245419468543038488,2308629782568744379888528384419723834823705,2308629782568744379888528690664498496017435,29856974723800044570455812831876125,353583896776796470836774495817057768479,69726994937099249858080511279223786666608617934488186092903599240029666048021639875260364467121591328,265862476172014913714006429475520648226,212686865157322237048653658938628543523,212686864563100137711684613937781183524,2285681198112225057052378845966868894528050444113978060209510460900041368403859023895731803174,180786691055417244786286724494137725991,25962128092829455029901055595910197,233962301564917944991317048532981879863,455767690506018993347859514,2703702151933648721566110946363,3194239696795664047225722079274422043466986683468021985543732356822235508813239359,862308671051064206812776977908078365212827203151691441911540028480,318452982987148985204094912083050910086335838409623283864786774905848596730951,211377857977202736801068982284779339188727708572340815220690138407179774408157361604039753,25962752021862366931282220647486539,29856974740725743986883362989511756,2308629783948037364619671061099467362276429,312388539099347892855931011531362997326,36348613544294680064089377620137040,271179956003212031039719917882912281683,271180037271499730046202059476307809368,271180037271510610378578591138880164953,233962301564917944548451073376585028702,4437085414222491804653987861663,2177924134394696958790757577728824579724487,24989711445502495691963888894612680,36347989616469513300632327317918923,29857420400348812579478538015904972,22068687851210498055109441380160719,249914984625695158819220787050254603472,29858074159635621081234093062395089,281815159173355286373839906644562285778,285803330275256584802972368088396666067,157130338172143902267518732275659071711016882803925,249914984625692740376979487264837768406,271179956122054274515806374113321948385,571203542524651852774430773154015194530703316339586664537778715223338193733413659919313627610237967439074,904032306555553959088324169678836332726997033958282532,289791500822568000662839593871653606693,69726994937097756431117630166238576291201513956022648420895042153630436701900626665021104192042931510,69726994937087312035928192645700496476069201759290501698515187537652222915652307724283803821181146423,249914984625687903935524930865679078713,2047303554053674929165854596294736162231611,249914984625687903935831265800293750076,204715715923878001794837172006498735421,271179956122074826697839982942993782080,233962301564954217193286192484198159682,281812643986184034713948628240204830019,281812644075325390720066467934923658566,904040344814216246511890287541567807235314452946588999,69726994937087312339618421835261931836500624297681090913149125341034539186141478895650175300125758793,281811264752620426047860531181550572874,291121621264178891503251301274023040331,281815158975264327168581900466495165811,134472424053356799471116692638978624781721787176349,212690516020814649356425727430185981401,571203542524704830630848146949262517047941770558835554931535461831526934241540301729371452738123298084348,10544838505994917615988695301111162089145938901406823224829,1287211729547928504647561370817046115738516938911127039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30572874239957991707400248867773445118118731926634564805957248756124663168640416494193969274512196188158813746969694333038282355888024951984638675729859255181080574271918399058679513131235393515827324905935689156216959779232068492513793069349213027336084396286622458362519177712236529127718460082137723342202721409788757861306766266332370758174272095865255825849308048363007468838856811364811176881362620156098606693774742785845632879149048490275452710664701806421013942359233304236427229891116137765326950117602356847639644511931704715669089142086551868770160622387566636536320945545053097467534587616182218102208489484812086167567901145762995865486936570212803137640447236326666950318963268234269270939639958803468782767779562165664846746505747315507520181692051436519375329761924804577615920662520896244267479257233901620598934609366902586143841329286238363461208195982143899047079168621644274067635282371445416265173624866068496450452214187369393762991284009522302604376343190101885501331378299897286135295295240260126172455356585491372340835625939962467655121817231695211772360617319641195649447159311953321029634778187806398557454028257613726771212463752357327755584796363942227246374529112046540148955625930455583351989901757651406826159788779834048122729068343676680147284188546786081596815438192412828652634753009558960785387514163042617800356275990881077645889514926303113851355450999421186293117859026425592975323351210742422035301549111805442605008363324838689766104107393845835652732995102614886818699344419464541556341206899566280148874245551995888207129760935753982998876196165203383136409855858214315647291687885701338290078215573842351591611008425566072034028607282018095328307624890102877969277636190099959055922381122571458401260932473292027639639746194196428626478079061662877347672275675385004965508386630383028183600011973615432627725498850587854913560522844700307515296892415469573389776293132224710175194286410612981913587750996074347096182413027717833481980647771106347675275649468737727930751802827252632823897700352200596702772934787187582128856749016710863442656345066980912916542741501537714746054154807260394001929618971102918786062425683652713417036865826871964214864681283913327612887049281863258927022999451160997779234116143029650890067017988667987319032369269543617005681907688952584540499435612092764758364431063839401719916765263139706925953069126468724912385293228040337323078390218829410233762399707121504042127912046000927701025492560552923511647563910926224931385973654190108516730474125730166650529748077191736135376297961518601947632394234526754219951477990481832421552102195751346089784740164347979389669023797516207069021848537423422996178385292449815395779245778961163414592589715741763168089959862988482430213859990521129416124101230641919788052167781386706944657580619446792312312645559599485964827186932388206348632171386618316810375950971844056863281403017825348977294397780439912159710746719257899452216547149283619442933082488569937879417980276979691174472366619610685243735667606253402024651801871264681297993014988154)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [212686865038518680231740483573186860544,1287211732447319389738636352083324209726735972291581441,281811021314183953288591506789509633538,34401264523347253393620483181909508,2896650335486922270927977336381814061733381,271180036964461581656322212317681587718,29856974738307892275596515165509127,25962752094404409668342884298429962,2308629783948027463517798767140080752793149,149835186243697973713955734800214701207379829787234618898931534024885091852183806799278342914159580734,249914984625687902164655577962431288896,10691910169163352806344408622477431478374183553507003209282,265862394705648344612942549387177367111,4679299420362882635243105253337304653790759719056306673609822089935129182020618940830007528091266989040244296,281815158995077412426246040418568640074,265862475835275876673440246468148991582,33103002145452433817909320525551257,271180036974392908297564157524103141042,33103021987555305858152680596969140,271179956003212031039557772898600752824,69726994937097757645367205438142316217443399694168081359528018630422248441367160890977853288564758314,244591987919657471765212120125478967083,281815159173344404860799685675424421677,28559851265248772599962280142051119,249914984625687902164817707546600707889,18056804426210063244395275745599580515799894870918508231041436374542928493573322771979694276777778,305741587804222453913786512211288921907,122688149300,85178064444127090759227918082405688099050111331610770401400630,2177924133907869592566920800272141586536247,36997412994931793837440328041502521,4640294272155830270119013755569006972033655177921987240770378946705070123806197335906185743797626791282327929120207509306,265862476172035466043487901105787508541,4536115777825355249546074101566,54455112777958980425535,27422946905149826026989546490664769,1426203646406363384273394833218,32291636405231357677767748917237571,26449272401930184010183966302771012,23853123972658047144816119916894021,25962752094406770851597516214277959,3644650234838854561045811730252,29856974738307892383682906222401357,4437010451524300507314308257614,4437086614293658086721343985487,3644650234838854558846250686288,29856974723800044120025480812861265,32453915507237153225034192329906002,5506654725619777226352996063059,5546268806876909395149768038228,5437272044353652465894066198357,5476886125610784634690838173526,5397655544949697129464526444376,5348137943378281918468561475417,5556111869978225804651614345050,5516497788721093635854842369883,5159874335076400882013458011997,5120204632899912386988392814430,5437269626206829298261298419552,5476883707463961467058070394721,69726994937101239090251062159158938777069504967021384445684038782541481328156131773458062383261325156,281815159094115033715935707226313070437,281815159173355285193176217340144260966,32453905642403350847580440816523111,34400779244806634040597222914266984,25962752094399687139728229582411625,34400957528725801118401359754041195,29856974723800044570455817663715180,30507200271690417960879507892901741,29856974740725743986883362721011566,15578039514540277747539672810264431,15903211768245787010152249087956848,15903310803448929840574241018222449,19983776327666737325172204517606521071232882546,571203542524717054339283191703993159973715045819211248460394728692526623517114544523566496455011645953907,19983776342956023431629691417193557049031792500,571203542524717054338068845767087368357559119626533973819818179638743582764942788176002253644962473613173,249914984625692740376691234898991290230,265862476172011286936547585587996530551,204715715923878000761675388690687989624,22068687872975737888951016173574009,16414829489969284127477428128339126327112669050,16414992826172372935346372078371774988754130811,9927211731502707828337151630543349145343076096058755558679361504754325752817544347448971247572243638499153788,10073617124970918804184276942218646020398384607877075559080189117954256721866521895465399266157313451277686653,1287211731688832716795413882423629771671471279035389823,904032306555553959089378864863612351303845885512193920,1287202963437332084736957993318950218541094544068843393,3149775534528534628183070821031085886851331009356416008952580644563196867031504772,55635704398676391729029,330041766593454182076880774,27422946905149825990960749471700871,26773830569670458128924066040616840,8762595218031459423623622881810313,8762981469831269181649889574098826,42512980422099431470921939364714379,41945072953197184699051416328705932,45110396607160740651623356712458125,42269294315407874408901713030387598,8511596061657440933531994510524040043194985980785058912515222983500692958289453389250817397528463,3169281252668782003083959244688,82526172306850385142417378626537531941658631623899763918405594743136026137801707499474718571598337678688421943185,110355506171332270396682402819027104447519955097490,122050106444935443812638136172372942601660574013331,41965017434389698994899431035885241410077246356043609283158967218520299412,44866740315003650334097568948262807,4640294272155830270119013755617898818008778380985214515010653182193138332593405970622128221558278355222833245003448424344,46360887676821692381557350446408752881423271458857464912246767765138351057453880852095379396122656421035348186397556786763675,233962301564937288689874613543615076252,9927211731502707828318252679708058190964124050880460099554518538902156666953054645829706132155993719638857629,43893095500583696027472894103885727,44542112798440445962242664922519457,117856573349,388070205934956382462777256,33103021952493062383989320865028010,200727545039833596032168960623320176555,29856974723800044570495394712688557,249914984625687903788257317617523234735,81323718504470182529737949639280921801267945610938872239180805929098586897313448823006594549659076049661894858675,271180036964489387983281088936362645428,44542201954304300019425623144568757,5279133646005376947520297605048,1032592053138904840814101307173154207594602742426343932887966215473997393928041507688092691236552090851260,249914984625692740376979467474166257597,233962301564951795799818077685403883454,9927211731502707828337152055576292540979219186154579033592611805279540714223790631568873776010747823491651519,3495972896744041673226151106496,147921341859512836823128127991441373662746747223843970991864628229973114914311740781896433143958116289,43893184654028370315877685861259202,224648781046991001295409323354884249545,180786691213895330479694563797010487242,1481023850745346749501718801246537436633037,99063207886,101210691535,1380001748187997617055633067472611123920507764217223122,2308595886605814757216916190020372488525781,1032592053138904841311606861462386276311317515437034147868464432696921131972362724864899970944677583263712,229281494487955060115059328383487995190408259642993798618612634517134151416538121096140775,8459211355647625258999087960765941953081757879956291317280933215734213333795484661589748551142782514606839797,92608436527763298713849166301662678601050963254771135368140799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6788516291067672186582975936626693647209083762906210874446149833062562906320547337112468202663050616532966368093671759651860128475005778695997255563953564236428279423746339102552203671159146572412270852125479748231464615707302937778154771792673129339680971043297790811997024181629247648873453735403912905158368103460778492953176482782387448257231544041644801247071430105313481368077836301996197943199281585174444867692206338726895154379442674383146549252760856001511380523724803614230135812297769233265199596541063632653850195031524428741197327705838166150246376701043916829536742156608621492625961266412793509627130638433943274646747173632256058303358969721084439617722902300885660405091266846405649313872368272006888344847890954576275102236006536474994989992810300703548223974407333600497001123124321127576087699398551299597072140213738517754671089823243267340827758356397262427480668423561666484363795025002483573559090928189770305869888361316416958197901596222977752625728716771126970725223208916897673586938987816574082318307735040134522126154747388581190063298138321379427429027931937724324271298984656430866531463111303432187202035175073022726539108308814476896739991929026013418994480220624095614393336523558078886486950746499098144181983684432629190665836633758189597403215065683906923051822103134093009005830881415427188536705996056785564131357866945360582014041954154800723493740080870723718829318533878444418170680856536940228401232120721594855292336881758745124001654253996317151795629522167121033214969330902030515139225637248748603501170196586317496801913819459447528441177755529042741062037109788697672558539040662106125696601690719817620875942938318716868924436887406503503562992957146428558966714255404694647086761670106742402717947239630670223763073784022856906406705587182004865285241101795806599277324803445301503693953276306886401918961819833168559140222943470976997143312742964755271818492634765226253727625957759596417888114679218714731397247574864129321396951229233367436361512767660982043888750153712828720914044317880888978096671798190675574572933549191685839243351468715531648958223265939355763590551501133294921804700825707857990341674466051378247171242128336875945477491373332821891987685305913935950443135543431761258679336283613004968887011184901245371629248891936916895694910596337892751429290958563743014296957352189755071768032663699389443406635870252101803923937525819437089520028121694436035875548350895770992722798747899777483360046750194774822322579985915294049598484879638099644721608485073826529595449238774271052501249706759758542895533524918213704403782557267029770455545143830655637298873646398431993423593654042533558894045358915774780159291008800727118272931176057206539246647723991992381290611439248486736912594504380854995475999958890003760791828112199491580274581966491777947810220645482791423701511549688371860448638714166372285703120921738573184445820723013456233043882947374925005379604134853608520082733809485779514460049207861340555035683950683328218681708888368172024812982223239371656836769259872159984284900636284714304974628842324657993585808880628657324031037182603260816683688054047552498805176557189073617393030172992245734736924306363040628625845097253296406451956688397071275932931218203053708152732449259280710085078895759223140857574303401283268233191195621224930248252689118742932346817121571307920980984066805758414427536977147410480655758759211052584659864098)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [303082807244580152652856726250561214477,4679299420362381972530396700105755474554984048915305593366520953939576006590813110816559599448473875993696270,68034348674502946854927,666201497081014974877853984904335057543105383969395579354232948345392544893928998161209863235317319611876861153122322,666201497081014974877853984904335057609801627370089707918209835710396779817412509328618828122044888000434823825725459,27988463682611701148466162312989471311139864852828869372988755440150288819377589884962,289786876145961771415217476801295685669,94768240678,4679299420362381972532385628978837597916729277602287264478582248456120367756385526414014547475150784461641767,1916619174419807798114132887580367580010536,244591987919657471765518364900140161082,18056804426210063229573888323223107501582808783820145408518480778501135787859729861049560010758204,1878274002845327808135133861366584843280989416692215017307659731591680674124430648913001977924,39593719909542588444285720059877447,571203542524704830628966156804478353938859185945369187186704673323080939787344824911910183768225185110088,1032592053138904841311424417600243133852797836951186435215598247633498123396371492744842525264538596808782,4679299420362381972532385385967365800583270895829992306522791946930998002978768515739923806425976522684864591,271179956122054274810954279288916678737,2896563935017990779398043879188531699062866,106870600178746003567644729227627030779574972110519428736686163,4679299420362381972530396700313258518517061492037241682690199523714650415237187889615369877037679888123926612,4679299420362381972536365307739938867405586511898521108077667301658094580622005879950044867609014524146980949,4679303900672786232908285392062390009872924280194287989925469594200192020476537423705617971264909097513883734,4679299420362381972536364943193090206805932289500176623264876615048131796044172077369866174863498538037385303,571203542524761874104784257102190281129170205136391774854240399980536347594604394411604436915624635111512,4679299420362381972530396335855338182230783251516198063956725958488293684314652876101732773403920400017102937,4679299420362381972530396336033198451348107748609699981118180423852930976886623670506441909487100650959509594,566442171894022247309630215264622278135761085788813842047332119958054624419886805577757715907650670289967446197639259,4640294272155830270119013755617898819405101302712282869585692903495345967991084590007757757365993301433630085268862244956,4679299420362381972535369932692177772360991787532926977172316137427842450448794521581352042760818102473168989,4679299420362648983139563249142277185544115618042470444566513352676254717606137784487481870983760828665272414,4679299420362648983139562520641442600895714023244255385746923361773690073053817315057828218894653876712085599,571203542524704830628966156804478353884926128574609337949033403395581219636030674179903970167111175739488,4640294272155830270119013755617895835465682843992429937292204022570305365254179805921453114582131942476648010068609046625,4640294272155830270119013755617898819769351720004607070383092011024755762986535872330033917600708128259674638744838838370,571203542524745573838387689935206996320604944936536642303441866111749518947297744215930354121708163668067,571203542524745576822327108393926849252898433817461682906178770895835823590081605574887336196908416866404,4679299420362381972526417507130448360877406308852230456441586473121429830369482948017205892461826122178467941,4679299420362448734354944571026336613019430411291752594544821273509569541515317770652557745539497106258106470,171205863518815768355472473134033857638824385155851175298060951083717161851737086911224663512679767163516903904486396755073721908313702111336,33055370911573696915536970000449894636941009598325199743335426839681767424974673209496500870649197594010497181805518872746089,4035079456979211049259884033258043778923463085733056609285647221178902349783473609727281757759329207059869862172033128554,4035079456979211080617131410377213184578990325856014788460184998252564464646093199089060364165675909650382098941329119339,4640294272155830270119013755589380316100668914796848830745360716770035205475212764821127951309746790062987924858271275116,566442171894022247309630215264621913833468937486295389098464789264367446250339530171390508503146846609868888142354541,492563410275782598786606937652077584622326397564904793049016800400948822143932899327610051194553122544667946651850862,4599946617810722314446661049823767044159767650242631905318193303951000360580086937964333949560711024547291274093566990447,492563410275782598786606962097504190009286777687391811954563615003638023661100995081025492764193824450327100927350896,22478475410929719332306317416314324335837476365287231939146288903793678112827718874642238026134317766710218977248443013109873,4035079456979211049259883198875883666317040070260654119565870667017285596333366631077515875124295312243055785810092726386,4640294272155830270119013755617898322081864892925640714203444756674505867534933792660040316902016408274133072735486711923,4640294272155830270119013755617898819708643317122553036905340294535272354858875874331753104026709839395898820788735809652,676029001627744392618781218122350115193814998296959264110150460685845386045438365985368856864597158487620223603153013,4599946617810722314446661049827835147687016575993014553454004160023692866451262521757920175215981395925495542109194786934,20943992875867512290991699567990444861836659027911823876353480321211578524004280194742463344074157332369871692932922784591151059490150519,2556639755354920933958947701170708600363909660027286918029082773280460349500753372447750119616588101652529349977296251449530606786680,38095922673599342684379927954933174945848399209299956773191711458616972812785799991107509845369872175801772830576852649220217,38095922673599342574291994387443133496178364680150468418612640978615830533194949584656884254954515515885332146964337044592762,567673484587659574785013857846955177229845715303179285773292653824169651173821036803979624663663640475401996629809275,37682762693105437108200380985603070402571601747861744983570964651190553208292581120662275006873527238334084323139149726062716,37682762693105437199947047320189674423690404047234849424680929274029544990534686551185135291435208213621007362638237717862525,249914984625687902164601490783215589502,102285482111,102286268544,2052702877929124645903210152585007542147205,281815159004974887521045105129060309127,180786691213895330036846605238414874818,567690619627742173359786731938905177570518479951550494489947735856260411954593515499660676856569339057550417184528753,36348603640773332799416643804240242,5538029581334482064333055571951710397128792848001810752961180460563917815419719169446549898123456044809925513028479064468,1481004571746467187767210688394810408147395,567690619627742173359786731938905299016975160535644871779741804323299604883979005378581542341105113606469560089811421,893389528489530581042244682651322795601979680449261345541096353268494125962517527983721871593254276899167399941896582561407751271045989104444947278424283647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 314476586941867674724266277268200532636003027378389483262539053408417668627844617355040018809637824801698616992642626718818007017282352594662792246922286892422941405206494269074537950452730162863678799518818513292030861572396537169087329212422776764225547204935437944654989315417462585735872065596083091787015596677191280079696426994737714180417589378949017655984730031269261841433742106736132033552335802937238340107573065483988446968586569008681885634314027967055971038162390739452590543676784269219008439755781124713620428576978030025049922216794158547674565259977671501870864026372303412356916071069296528748938702385280000174383721558857565018505166068058449760416437911026717557408241508840383748910199823658087515849660160818782994419364976724989520974295603409974696513596168624201863296490106540331237782848192430853061672027543458843446462709010708660780146423498733039333792229863383348054343898640102384139235837134378428726423508880212517186167139166471364695223971203152514247439836841976677350439177322054676690645588402832209204144062728978571024152106122188438830890041549309181659337487237860363304153620497556589302843191137585940550129603934659599384931798015272670949983416596777594677867610737297112529349778917361077926122591849611846129254718662863745992666235880169214094490588255222581268010722687447618442209406685153037692696224763765882176740916986547093929322871795234642368022355956336379839209830490516150318089471455147005737357505368538046273070415723653542218584381787320487793795175363830489299034209805385859240358714346704382724285178117459723890811729346308006751166866467951316575685844893037899376705292362299150926641200478207355333699201522148039052199752536688508166131254366232673724039082896445579589691653826264857721292548815349477614803951409800249142504638882801283999508566666238796665214708791420976459524328260083589245564165343699559914832649670695060145141035537944974692222011285559712265423240806832697688832903024699476150858953179034451494717310058157711624234903158664969546706084407931862357223586213598959540569258168548117768793358515311493847573379121950389086924929503757087628107331930973843245044224882660840640404263197690887369882261633294555893203374569207093372002478990318706764157303426887668110194314068378546611540503536176361381940748138377275989272688884616280596494258205957142229805477339710798817791650211018937582347535353702044204437896227543872412491200277722960797751913445971941753503184373181417670563055658604299179252383729252448088813433178619701104525173469407594090356516920307689331512233411855497434518739701684965571988276743897207733783084245810038226558262128811516082420761763374886329178035364232491892553595339418701866434050994130332230695608456696022263916673222119233854556357946894077293560831953713000307772542425510471711297076131963469981399895637247596232693356822000207576874967996308848694693610851481672814404380759559009989028317636818313919720204360615454108949766783077426141600310160105095043615318062834738456693949)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962752089563983915312908680469035,281811021304280432974074240026029595322,45367538330292077071016395893336201737179410302398066754955601114633253722293351589374827451478567545508815380735512134392507,5538029581334482064333055738825697578449893035112881547457439413900208624533216821559175509234372121422468483572392106690,126048834611682719886648487571193446221512209919201650177730446662220094083002570214466499338382351043,36997412991305459100454209546623686,18056804426210063088760756927977782005976277887717775959165436594614806938570188979218768006126279,9809162813379557668365207738423880430771185112591521815240,126048834611682718854501910578095672519951419751199979819100604181807210424401578819642799140859550420,30830530399284353119661683441015547,252563705030937420756268510750086437628,36348603640773775629360802011060989,271179955834848555524960163888471218942,252563705030937420756268510746865212170,30343732759337937568186120579783440,1032592053138904841311424484296486534546926400928073800219833171117009290805336379472410913822501269412625,364890367446768142612498218911770254180,25962752089568706389877770529840053,1032623221595244419149433691798473719072635816528756331532725309104317310374101855912940041379689068075977,27422996422752135257797150006942668,1032592053138904841311424528754316200940296619254520464532400711883739530319560300687144450664485790948324,567673484587659574785013743766971895057121337824501373226261675410288055572562818838822466831212397321000533138447356,249914984625687904230979148989682457597,5159888844695209639769773317118,1481023850745019858370272204675566182571007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 56764301496375109364818054426043680475715939733364995201985020833177269469810310421153419545934205991083343245977670191803580069117932835206673865464631274309031976197928796266592378139671697262749170653558885540399915883118622318960770576943322991822110413997296162879976450972427209756463705755374272159273438486468873073153026367342148644537702862768626277549641093620891193409448956224268865934137022376596208472878257387192590165110159007744801757032465420649393380492839667047647063125639510750781720197050358187640031071292524226681475551287853744198972967804650426592191513200359191725207164495173809275551769266663690758166976660896453820635293887086038875135434545405503350912577150818548126027558445692605040537258238620745251860167923823288602307050744871798707095325468487781495901696033931152472994825430413611119795771636825587559082076890446879653413791627319780674293545650140676142764868932252928003630219324782917651644666681501383482330201228177669836610541696660657511549566996221820483701274584062202301697799615601653265391314650356658729553794260598849457262170862540009899057425398065813494993438007724685688371397854280532976523008975898353324519804622722037833071470379630766817452202839153764105135654511640961831544737611683022475720382736040463553066268785383286298496648956241454679743209823251792822728838470832417531982406199009634676446943201932238007216894052440632588243203811224786098637948571348392541903653579858119510742084633944322209641264083802801909462705892234733744362109762536797062659857302727463110428875241155612818499182577606679813181470885425457583974738183317132401094026144339956268255246737600754445757974490004368992856127408882123746204051080834659451666569797230549444314454905208856743391987395837138607774998251330281711587183818447397505835582189863540799755926089258775534674319284746581998325718594138034037113410005341403401419282296143830952731429877319200676741577650176358113573360446995088871526095580601313445422068001310019420941566169870421166456759360960575082376453844829213369922523086004783383465153951839243959383568695695183558827575365154721052642605871183949509935492408832348532872240493457748627651511091233789105442138034396090369195115733490049691257598383812348353106392229528047736012298004609867687046236427966230676316294933938360435008834811704565404226066749441560609514066257986199868425592230484132846494436095942495949027874266966593898004502567256785692589523691529146225308065273382971281245634693874641244499267204790155068129785571799362510331265306079917973716230009552353710065144418242501417064423115848344304785868375297113410225146941418093418992747110178716830172720399294720926955161511241596112195108700775006839492792640925580005533863580314378161767475809663009274317618332281057045873651125767446700470901006941893351068263195830530810822185604097543878582957730571503752)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [877108569188086326858592593098039994441630826592665193215326002176,371650874001752695365766288287015192184121454625813862568660385833775001747393521470470843513053340083111922384428154617663167532,271179956122074826550266030353585806388,303082807224774321836418643356385811509,1287202231928277182200142455520274339261030427176410168,2880230381405864966150314588733096420514891,249914984625687903787968992674513067160,30343732754501496582094242084232542,45367538330292077071016392613261211557407440860878178392653019112691886652880712513551538182059767766317641067346645141790047,41948588729513831154750434863390074,37682762693105437199947047320156279252411413962531920692442090594469931919448008694356005270554442696437530489033406334213499,4437085405367838472092169280893,29856974723800044570458016686972286,29856974723800044138110248604310912,1412918410965138378109430670095694985932200525997809025,8458994099313908439651336428030901116011549203022915727107907796484503605495264247583138458070190382873943431,271177440786321753299694849295800606088,233962301564954213651421284744609406345,359576863403677153798818078271645523338,8458994099313908464097263209912165935740668716931711031042363972640546985780842395850679592150196876872883598,8458994099313908439651336428030901116011549203022915727107907796484530829415549680498561133623937258959773073,8458994099313908439651337642228614196917816856046010400620501070365294603234674398974152581935592509999783323,8458994099313908439651336913727779612269415261247795341800911079462729958682353929544498929846485558046596540,4599946617810722314446661049823764059855891271186492694769373838391335429898561074504090617218491405695973220635069488606,8458994099313908439651336610185765201999247930081872400626081916586661356785553733948809908142690994732768737,8458994099313908439651336428030901116011549203022915727107907796484503605496318972529251337297969345181359606,142593607557883122593272137754579999119674698604673233301139541166804592185745840668793924311098192712586344360916770218337064326746058819284665908801559838933626737889520617368220299554233855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 48831022169181577922834312470120742048033601589453811296816327599751199819629846714481612124546535203352144124545967654505021416169093714793466358499404487795608688822403153677187892447820704813790722191057799140388780892618372809020396541345090882302373530893376487351234297782326661849843616760595457863018997407677424834641411881261816867212179944298431552525679926584120847109926728899681177993694239960844625193635226295113139381802873868300445638293065417062004152883976352916856026228456059284014364522877010755285470089296775498047600121531420326051584548337931526645691646450838596472385813787748736794317115533520832630921312012426538617908083878604398927301363126729875281668525784712468897886270183943668387645692449474667443752801775401793997107647332985797382645585382691031593005671818785212328272255082280443920678169038825566462475844119554682650845719026532082932038357432403982288579248155411988359859369547611351340085967014707948219140365315932597299869006006571855554784769677540961004003534319957910605306354643185849057367341727978531087299246631085710801545632604692378306750939687242518252774443526141790805722540571676289446092052409315929341375505242033620088900426739101798362936413220886001772751870949859858936566445259042551576731354589465006471112068067385346527587906649765422772515193336901045919470098105049292277742129460424221167595323634999983670464878391709784711675866339247333380794597548309102349714192728780391995311848346705196332107270726298483465167577386292794293928592963464730536843236767624212726497148739173393788778345289391932548906196548459041567676907023168585942910013242452266563683597505737730639511254307425735482406317465031280670813425264774991746192731388328111511488809931845392045154200617520509784938335727167097374990268760950543877845315444296033824191153849880473435853220500929001604354139295283069443396737817452023846117543976763234734281701717727375516311140424216669668521766445915591884569984757058614678933130245380571147125044629609961458924705625528903054748717755507632990264420866971275742270120711141277169476482123840264153163858364432428628808438500215018997191385018851954815021779160858266886974125610291580734956128357400898291449355770459196588873406504618980137412524164747587211112140083096822293121911422263110068660184461328903617107108601181861932728832204813718411181039266488426120206000390437959644800972142452641995574612908756080918206975846564516985940645816110142116887636977626462971348978534716790686899858269691295183463895084113896242725463251728745219908129788080235979573198805467909457105308199061228770195249956326262247853712105538030050852383094232699912134637257806810405326477209478754445619174274873058375973974950761282429085245815840206833874941271477815994465300725681667518516253649840660114455936770128843018880213)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962752021863252519119547878776372,271180036964486970131641859677476363829,2069001871613459173593639282693170227158582,285803329829580036330056983029484068413,42918846523059568028655923019423294,134829235715175826989186813722765879493314447220292,253236107503818568847051875706982669893,107066489577455947733575308234805715739897082639289666769100358,105259934880844975599446281381400248237925736037054734169087559,85080734054259977307366581661175127626,85080734054259977307366594858267876941,138253991913213185178547718289151762001,32845135913176023556158766180797300868683358563877024464964980909582856020536535195219,2373964665282911193225364101751031268515413,29856974738307892149493521744043606,38332820851608633119013825057829687739833775873046195575402272022373954614403038677638493680007953372168836980311,314022468416398081033993376095010347465081431976241152787915421093927994685814306041749622379125420939416981676858968,314022468416398081033993424986857718911206222271869968101872211369772179573068407613763190745635572241573130331594329,314022468416398081033993424983873779492747502418937674612991286329169442668284321309120406884276615259497930078395994,314022468416398081033993424986858083161623514596070765500979740779567175024350729889923425460462398286126606308187739,20807172714433493295729900251029707854771886774025740564379372692996715269608009440147248574172202646114815778586528167652532742378331740,314022468416398081033993424986856322588284495203515393062150909162136781894449021984227383030689361444732864917773918,38332820851608633119013825057465385447685473354593246708071578335195785067127632310431089176184273273610781695583,314022468416398081033993424986360395674796435629714585853725390529671723422271059896322726768742412744560596956061280,314022468416398081033993424986858022453220632542037287749263251296159047364352731609109851462173534510308650205159009,16458891953818143569227199245614054489710501481,120541453933,446097317110909466358947439,2373971310124390039708249346681830655827569,314022468416377922510927900449648908470881730275729124673657603239189599554960985064695546250325390528552980682219122,314022468416398081033993376095010651007095842246408472435306461020314862477098630037096283095663383208152501550423668,94525522935330267743298888276153386754009708053757539877609715376116099370454936030954748960202884622262152383373542883761094590528680860738885966208633,4599946617810722303247116819531624307313721898864100983302235285031973470755996386902456867145920449718746243031873199738,19960139378827648578792758921862782,40567315194272303165123300609859199,40288013329350044786304,2308629783948037376709519607059730924838531,120974352219143707451026935364485291653,140912772155917445544674113269290933895,4679299420362381972535867316577704891367674743957390041922934217332979286396787055889180723586538026135821961,1256566527356685262367168771648833411916667566596468904135395696385245118011262838071898159362397925809809,18824324472458768444223765541559958,281815158995071367797147947480680504983,10293792992105965669311846577347235168237926499021845294232046212266164685128878658311146659136697056045047451,30831451430300949431462811024137884,303082807224773112025065313769204489885,3733735970368301969457898135199,2236792334680197375603630554472102469556351358583659592093480511528879464387245050470981869217,211377857977202739451514825689116686364663181838413717930202646484426699974901525388893862,120970133448221073799839694890271678119,281812644075325389539402783025867792041,8511596061657623273691466453455791422042317262353511543696710563890170703534207048637173703548589,18824324433768419273541641257098926,1592493111791246718217807606871770631120832562083700399,45600675622578395651763,2308629783948037367038113050142697527189172,2983752661134004439703472112055684128186037,281815159173334733749390673818695245495,303081509101040876746742897576557944505,16714508108865358656111707921325755,16714488301824730090027308998467261,134831242885678234715287371766528706132179909975747,30507200271690417744706725779119812,730410298419035097073600113101151981379707319350861509,37970849813664483375029323817426631,1341088526040299386332480029373716878818225209568665288,5618724890024697957759803212983386264740602470129132930277478855077119013472031552649003743848843962720071999716509982411,163707095507465858256234090525961858784857899146960,271180037053621070811828468729099591378,10073995642926072405080244167842683614179753421898302297246886840098550255107503473639942635092156916293705428,10986197227977548921017016190295895648914233931797322014421,37682762693105437108200381258842508490285493518807987426305681499808164080135680053593082707305272516899789770725138855206614,37023472147210935568657404488649673906375642145995588695707432403050847194387446604392732755495758256514114710718344450023144,561516921119472938775227178932570302240057779155446644532166528355125873533739291499049314482877619553427760829538025,169708076022960475622626223186913448023683832634919202472334095245627223421205929311103809726136853571234201696538413912860165206421247467242,37682762693105437218295036248076871719141071447534459023172805266169761346601519187829469713710422853225727614903392671997676,169716844507807190934620399767686415360023895500109801247614611832395925980632285120218840836128580651996713848147785773178876667478504906494,140908553384959750830604343342869257983,45367538330292077071016392613161034202163263504127668770588422713487697540217009100617754067041418002757879694809958025633536,7117975579314522791020274648816163963144862418500426423518605173137156,107677697782156332955455546982673157297491663838976164132888326,204715715834702797636837746145348460295,517868495881514447715634722946193004638501938384707338,140908553404816364501828823169871945483,29938094473203659080596152629403405,47371563053654512606990,3179279078495198955583523266321,350926332983410195683655685715863609107,29938936276057447385418354583805718,312389269266093624316066273632409296663,35121170814043223879008375501562694789016278718887960940112611850361974135920594096952145953838554129470768104164572822347553,35121170814043223879008375501562694792499241238692604773735668829853866755367554749857529645543108902361790469388096938024740,4599946617810722314446661049827842110394451521652166829202532264722837964292944356604545071324032577705842414451091939109,203420686194646150526582866313024085873639155661235229796522130628744204672914726269132583,33103031854804450847416890883317547,3044700021336636635558640740400752900252836375425129987504850594970485442125098665795704261648611234441058260641299846232225989369644,5538029581334482064333055738911259058002704206840042266766443207417376238792136624294080557885657684060428431996873711411,1747827161026359502094195381435814470262584,1104521098978861947449668380842029057175752682901151552,1104537906381506617713100182263364248012994331827314500,93181702348395664878327935800807336741499735121733,18418567331989838239479334831398728,1747827161107776361942944183428593639530313,2534392736104128146273929132024954225952913726875936502743887825195261781682462840098433946472100410236453884395261103679529027739469,348932491296809660466281005539713425231,314022468416377922510527353979115646318422425869418166911344511942706680297840617305864560957647432913662417033076566,1121691655237300150834832274096994375999322,1802608756779077113044387503964,136926061724209164176963477847140769630,276881890315982656971608431701992207719390161571680063406107222072230362082708870910708411020222709623295566608639058822568189794,4437085405367838472087873822564,303958742797631238833090160744459838235856615600220032671959944801125717998697748054860976154922267386204858373067486834997698414,9188887120091758572798648572893630014814166896,14767376979867085314798589668499314,116206206350159165255319121606387182688537504338711520140893896644310462907788441285517731214478024565,3127692823488630834009618857801012214456284643898751555428848308363132,44542132607899221315465899057323901,249914984625692740376979465275143004031,11061866597185375229435233374624111943582523266,33103031852386599208192030580416388,281815158995067740428888890052562919301,3773490297352181487535102893959,2534392736104128146273929443945251231753667030874886297683404600340242559263779257169883561137391916411948848178943655334397354286985,29938936276057447151195979118976906,10294433560195954073287518194538509563851066726848856992472959017781046176640629995570783778736576526380441483,212686865157389938222591544088836480908,134831242885678234715287371766528832235170915524493,106870600178746003567617509961505594521168275200066354066268049,122688937874,25962752094407951443180841907822483,388068877769407265973051285,16415090826825781185439049246832620016466141079,10348547683050981102456519965861136751056396186,141578684861917543494212716291667533723,17201523623840541539299230637105059,117294695244824059023558765582905348122254715756453,16815741970008914239983920435246957495251476393,205712778838913311648423129355998101982504283548446366685403914154,1414231471746114276988218872726942650177302935395075873523707138015899807588289547085434108801789428557726972648013763959197249150891,3327632183597052304353675854004430513313953705802839915317187493599351434158448559,81323718504470182529737949639280988497511346305067436216068170933333510380824616231971481277227464607624567463856,1414231471746013399232265241897267254955703943394701402048655218412022791727344742520590506706076389905721286429580909270081309089716,136925088168557855876139484319717531575,233962301564951799341646976434484289464,181457796563346956129909168484358561723,34955144841351299591539384398101118088656884955900423388110795,180786690877116401986188172019386982351,9244683639461965766693827630415735882691856111941798371285,281815159173340778526134768148231233494,5618724890024697957759803046109399083419502283018062135781219901740828204358533900536378132737927886107529029172596940760,93181078020086909823375234861109129228505150922719,9991430830315740791401658106011256045211492320,8564433617335172750146144725288694839113195493,8118418713364560287315430359655583623898767336,1922030465241947436733477295988667612438509,24738716992029085359062589157507844188656652769778103883689152586824851455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7181155993135304988249918022648251167908390962764147314325347928575732316426006805666378865630974421018991049936196040609854099741948722489671724644814075232792043637604071549439763165782613486797722020583756347218192891500128601219523528144606232604561285014245032473250369957167213304150587203448094207043318946149608722913758672677398329970985885543220219635009066066068554663034583995591717465403525473725164595416598140222242528821143378606614627722511945790631460675968766374374647512148002365281385415345540953103888154439621505201414058616880178870361540967276126936076432547194837709925476239359132173377856834770450412334672523195004385689051520351415824736365740799037609286686454879893610927854711308734562243742423051895275523512254105856721581273602826480212837538559419108769474825624503947802334182754121941093939287736127124373190190666320135977243368745836114240698612465543397610615408969417111334894633003759084042886300275536338180908603576859532743052314085953654485482590986988107661722449228398250160829529526094280651215580645356273976249935414528239800260715379449513680362666779484459757705127738585739104856229896378864023801424535042880326875862907528324722092474320718924101719693551867545663055849832849231792888906833660187697075713620570622371625447437185231148809590760216392084237399302885138334434164304236527445613572196082266942634317690352295511913907706166195699291429998390846947108203850377010768551522515249264299697372644393736451766679016715851517442092590274357943457373167562200595043590427363126648636636099804622317094335042635938515010794322477783592065200744848597214394655432299648735265864521349506210092712712311686483712794847505887066959988566004353717711267611061452752814320346923560167272089631128474954162553912499829005062887580242941519766601934764563247074144740717190280438634083963167755568969761308064119377122399886387406404186543242963926142894279058690216587242796942062871203825558395949671449184634686040261812995344772893732279038084696758948881671669445510309163865692006364209293320450975987690876515345744416597405055261322085998879122570665333879762778305494880656722029933786599957325299042068317944580220181172867474006470662795085202022590838292045355859344021363801760390608586996560493392652107521748538868459523856662428816161360227441761691602404056625582002780217810693764165091677207157272111267917541681636464999674131324293970234270876318666502858840228295194489581069663326328931700475972498466378599967703937485654480972606450151981597557604871770465796054863106268612512877376611304763888326429517529209641274327293089632775601629505466205840022474448555117160637487928236665263923652287730973431140024580299106812837697551654801946421169386180037539055731855576257098126257507559020051917047239409291834357029211766682525147754243071649852647609176844516047583403695536334828481224420483497101021601529068115632119166372161578505837628726912907821989522730452574495160175790960254597815339120981355161241967084059966992669988825563160874120834184944614676262189228646065532605375585617547132917364924529649295011125365065097150637397671805439073399356366991125585888316625283699689463050044758613146086994483672798811826996579415123970424086625643578070998742769043122184259711916050519323259069147938395118076063556333055584419258779104388174754553001726347267577597937830603660263358108592641845823583613263721748112512867868934062319132479092)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127616273427145656706151628732917784677,426754503997075399563649128,252563705030937421494138273698468503657,213351479155282403243475965420198338667,2047303554053655122129358605380573839761592,249914984625687902164655577959209148654,142242973707358497452218474596567392496,26045070158887050503703690162741490,4287252296636135727418014587560502851390812260271129202698427435376087901737248818735922912016588770517454249984037855476,314022468416377922510694227961323006449911088884077556514356944274298807745956067247524348374592992122792359154000117,314022468416377922510326991113519646640950437981931384324919857446851340562726002082667948115104774936916395124957430,81849801361941230921012501437155631814034095874296,314022468416398081033993424986857718940852617165429743280726054326136333660366032600466588093518328962523892077928698,38332820851611093876219900510362358856368048766806367521904836394768526130349350017528782966330623744402595619067,381798440465365174269794769475549194599934776266120813137202028799,9991713947239185524434292312597110168239481091,6253294247866785714842806613156292824559409561086819836170,15578505004176074127919058386460942,127620654457340276782883178291128738071,3437774997498031805795899363705171481740417887168457865766213907947800,22150292917848329553501744399950107,136926062239210356325689479086746902812,5051680052104832451299618514467779692699076731332461109534,81324305640115875988044927978159044155553859446075470825534237244106809966267417814856906827621606332886469222688,523346227616715787038331858836551187089623647345694804967992790209758738320478386430282906717071002564974882691588388,523346227616715787038331858835555811908466445450904979513881522557034550441468453447292344380645907133452585676153125,1159820562973945911116743066652889692381479,5738351814048855271098763283863948781510224034066055045417,4599946617810722303247116819531624805001416228987029416939814016487437899156768263624112997168255602772579233823493038378,316820247726414315574298665298966464656312469399226237690696877011905430372206566771188483745338379861009163342829266783919251756,233962301564946960096413498573700243758,278644593414998471914519520552975559707385354088565589406387468337572923711794,25111423198109535113332885581654124277511383157483258131882293,13225398863313522527997147136696630,142237781380779731308399799548368167223,1496748683559338275923789573420080080966150396565922106,9024147946090807727622075473780279607283238922298585260347,11278287541362962167298211013239100,679525195555207792109919067412136520857009300070506815,287712631308642090016836612108801595740153784227369824639043564274055417084726230450488939969779368120509070244202022526353776965,11585384216543341766510716410647177815297529547012906251796086525198429312856927901597638957699005475798367660285067942307746045266862411,1045432511915177219736793998464874349338959,8564183137609780910351833878996917417046712657,8564183137609780910351833878996910816486793554,100894116129942520879686773245852767109807026730817188435722879272551118030670301252694422353248100702,5578377235679590011046429309014257457665194501014767370349159513009865434513732313112638106768458198426111500090553246047,3913314001031556346793487091813118651547881387665089413770482775558766830781833579,212686865157389938222717651478962512248,5051680052104832451299618839065580852911316752004039614844,213359267630271092659865604109269737853,81962226713421201720851839336765110409604151373022858425672077,21073691125899001374359279021388356074654861422330061839905564347776089487176112332283183081343516446203008239406306467881407,1039013191120337572200427066132781879354207791008713662369937410071388969729831481009431421387,90623093370020684753342522883852130914123098137037,1901695945356599349683367715285,1292693916582717456362193858751300558425070340643674345485863006793480157832535314972971794328751338557797497027315430881587962750630270928527839,777481973775809130847114945854093224028355357677027734696868962280004911357087360473914460493831941637012662175493769112462436694773364609360354,154208866078373767876474032974746362340,777481973775809130847280230021349722859672889092506292811763496402324770294471804183694971177515440404706178867066550811122594004822254638178795,5538029581334482080012089720598138383686285637232660813461106590624343793652462990480204273467477992389327875063256883692,3501467527383861900730771470249731196581633753113682875887211421098835530805088320079734028921666108133374722847820750128700484919743521520955370580420019200498,52175932040566758876078599968280711019563980833851823113868607731345960001355588715083042289220311852215289480475547263246044248399752265282623971107325,5120580620046946336490675872255]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 58294142636299375220188670349787629554107165507573249767264093841075478705805799620592726977635588580571050443885618179333098768172718741947719088988599709159610610356429391293282850129150429546988770387701898107714500382962411314044564012328371173360850677522551788885056319565493724144292165777183295410424173730607170578278068075501505884351102807052598515146008042850799927084298278779048630056122155826039436952211529648505742587383067355901674869087604708815354757058052456381158865885092968506306801028585022141480756569251780977619482207045342566521303556190026728415584614335396331939848200239808139048268103540513191383007186137843270997232634944739125393477874446585234229738935693102027452298183877636309090188227248255898355807391913005096400616534776083787312268176610970417541690195407861992436010529563740832136935254806824540088654038220706735902907889943210309394980634393826406931302775669221542629582076627872735664005902386397100789567185222153395646988364852636586205343965696653442677623159868794442366781659348719896580272526404036613050593272622513075014002758407116046167122671845292974957020271261800785083842931800287972115595063149085494612541522809643341888660315796215099735084372745448373080508460924159490966530724392466436853368024510701812805599549895028438230072928356239931674575516877289326190497180643326984303439820623986363854440105580545786043083013428552497803896285692862922246009511467651563219706554475759295458563529793766897389567722136167676259632001682076966778349120190158869651893839895885692839164918212537493195159531929731694830725849343081605923116573189785630030628131960122940968029509156695299401087228806300950730165456675358974657295280412737882292194355916977922015958556020896430513631535839640241446725244003096351382596944669199074144105648922872485883552945306583867305059795312826349545607515950339827352763242384322889138445058540873011599610919578470272964415641123946985589134654935533504712537034935797890564458690768186018490056763558762774374712532777472614283671587779366577802037152605023193827287014151632509024023794695404335716413755396086531574287412166149787103169035419516059798439720041166765139345458789850728788697059713695280389250077483648845982474779434391314555360900266481455853025454151908495514172192180254213635681446114973587516306003434772397941229968720329787045784364753765145685435963547361255391324509466298239409885463261259560509032366448046948241311692481310946807594977889062698959686416520176311628388414896623618873192074337914697016831769677423357491328255158575913792476037091879739220614876672601345058046877415923496539953275486289628757519270853658118820907604924318530137797233702899571359394732730905043058724342310274496505131964021848634204376871024526662553098420356107839035272760902673991993437387840266080143655967105951414413279567249733550554907550717923789872655939872650858576291038403695963150270818210257808934734405801117040572632440353384715655782379555958793173955733350023068298936034)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [460617562613519507898081792,1496748683559338275923789573420080080966150379383988805,2572472061266967941205966677415570809894392263468025126941597210421885923727552774936911997234307509218049381899696185987,2572472061267078035863689908500365723574020471475148037274737103922562137204754681526758226028882123558223996020670440153,2572472061266967941205966677492980166773760062921739502830648143269947160059054317848831831770118390689506294269378405212,2572472061266967941205966677415570809894392263468025126941597210421885923727552774936911997204596948275200255302117204876,2572472061266967941205966677415570809894392263468025126941597210421885923727552774943558461900145592352106917743399379923,4277165383049858729540126622609165122279704905929000567286783172211172951836942002137446907385503584372785856286321386476,28198911700894220858668199488805932103610122181699522779532970777323271120391022941335666509148223386673443920294662764250385305887703672973828072449326384853041195532916204543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10843771556951301934911096117724264871447998603414587463992852647847516012765004519902934800453109001131097142032743778900340079272533827033928954617338094850635561826760403509905805825775100260520957217625528002607161982965886599588235782410458871215353372279726288999742095141781086696996439148469506306381935326226497911350509039956925146766354939709413791613670503821634596656370723904287762290863411430143563752182588797759105750238520483293937928778511831172612978154473983833162093624766890632921250160092850552793044302368250279230618419478431112306271348782597056286247656683886216921312753415195735826562810684226045888932622733774688847220257749968290468300352186575254146196130347662447323807212679071653853812158674536514319096653205411676733014688546146651583973586652138835205185583323626378481807222824891661142732404858969542956138516083948284757218448411479950878214291262631014050946731772227703408183941259846308173977181932775302502309550384496404573766074266242206303486343588201990663908908792558834696753477627263449370783827964968231975685675048867663496668261030387881486312325348708390358624372920851172667059702034986871072762047186918735075881836189254337036301145816882031074592809201515988219767942994463508379311905859595443626549573507705700859006210901492041469146505101107962341842889175672700208367161220219427340665512502899879301056887337920903974602873816429718412933374229308873906200828905768240619229668467485873676972472335580622732963659108579862775659412526668702556006836872844065999152085279009522027407753515323406608348047169813602363821744087443116929110953580138364407584285069422954396239018327886065941889232363262827010348790682929958430126001754428979661982689576983292356704470305716841828190657517824067321865887095894952367856020823205409725243294072755898844134679118600877318580359571616755023033033237056012797692411005339425769553369865554315730134366685671451003863279383705706328612006940438228863351852189201079070340867867893841587929775120855602369935832787296096688523412637720199850129247213153843336953113963765250612023738213499379741953600460726515890061665551902753026207201803535608734851322329041514151043111493643194898835387347937176078457799061497885705767453912972728223324253511518880737639929136829199844000806105410946544702464479154921760631117293694311125648375416181425804005893900844863456210180675177809481011985404452604539306398441064089778628691306518268487139973790735312656228852200547553922552124369821750320414372657850331565424217143365161885099776238208263477740737038487154234797245623612058586724026786049044418352379446426399068259922244106185539046120671068037368822841212232174883848133147337722800102483600111904298426229574210544446058210787945)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [45110396656728470197317215730115783,2436540451517046901664355394760,34400759436557670040780546606638281,82523071487761766677097316665325941796119994909291848254216057708907614316731181991862639008270242833249641538762,250574081778457597195904783995239507147,25962752094406770851584319121532108,2009142084206316353665429595411869469877455,2069001871613459173593639282677774916887760,30507200271690417942867308407596241,16458891953818143886143477998843836195359794386,561516921119472938775227178933564584254957016153479152052370978089792799059285430437890179095668178577894705987691731,140908553384994812483440413971558966484,561516921119472937408095314884231482826382067732434202062256733345951546682188883466933935054758304272888987541152981,281815159173333524528423154010167715030,69726994937097756552578900997681370309879542368170741450855412080849314183982826302355283091136095447,213357807742475525157982834647926580440,14318200103127936892524263376819500503204472026,30507200271690417744702327195739355,19983776307063703390506008487597511636887545053,1350325512351730374686918136544192476259550,141578684861917544822378289598755251423,10073617124970918804197207771398234821921456260061690306353237683685020089024384116736424878038124990135805152,163707095463903068420109254433208756959603638674657,172635677703383090452663436612175616476711105699994124605968753693378578286971708959754867089031328451630375844580421593557214435,9927211731502707828337152055576292541200075069251877074790523992872405528702226118678326145775948598653232360,13045344393151502667493254998048625164088486359600789759211,3031204435149522844069334132382189469209582545058800071376176078539093822280213740,2060145019191591904061881328877,37765394689204218183069365203752431660188939025916939884503077208314787058908290259209229895475098312494593690816210779874542,4287252296636135727418014587593102391662505034020093356168903882046924416133693755469236854427726020744711331754272728303,1229689590450551611840479412398107967907034244570012654154845655447388270162610998821317856075280649823472,37765394689204218183069369851727056976462409360326250255502219812549634576637349165818887758338673659046934636266310256927985,93181345580021984727114551189762340323710706394354,172635677703370776273469871441232794134498868074372786706834727437074977606895031231391036665019235184345091101159848574445528307,16459071642186876387295521959653350634409796852,2896565264570584359434665211514711220233461,14604483842678171126063670352782584,106867461268697840959762562143816819331680069394740636988548347,18198567897909798284192021653301050113233003772,314022468416389122055024685251512124001293151006685160144368268002679727044695373873639177475721366455205759243363610,38332820851608633118936400282412066240350395261466233438100568535992595283535888195900534805692124850985533285680,38332820851608633119013824560142030463180507686994559121493100232425309671271973362254049347486172256235046413618,8921299992337240414333398960455116248431994167,285804709508811731431063030512051758393,1053718575729995875105113833959558941624897860394657083,21294430418506025786934206514259845263562551551954648928953660,18912295178802991661134153389917943072250144062,271179956122050645967460099145922782528,271179956122053063819099328404272194881,169495393450287224308704798802158298435,249914984625687902164655582360477869380,11061866597186511351409974675896925689316648261,271180037271498519054347108591663326534,676071989424578165549359540188210831831152340596868248639959482157203657500025076361134192804912799673278725981218119,522114914923078459562948036965208969221392266678881411837536456330807658576994755613370827968489240854870990183998792,82528319021554951849352244364024244695130465550580825463921524478448300311288494640536705187882314584743661020489,44217762628805878349397486129554762,249914984625687903787969060844502426960,343615579006593158382684746884321715542,81323424936647335800519274821033150038041680252526649287122774430206599955143928640462195384854916853781771330904,124955209249291212952883235642718156181955713999393289021365281513992858635811462472193824535712900446,117295497826635274926587601555193986940717346334052,154206026194372191734505688885481448811,134831242798593198850035110392935510854925107668339,364888988044835015278616128166884975988,303081428020920063711476432574995506549,194385427414643349484000051543862620792336174065014,8238818232178861529706987113453000415717668790459353986625672708771497951868828107137526470235773221594735994,271180037271510610378452472757127751035,22392612142872231752388036582811004,22392612131991309025996220290671997,7798466497908767799488153896685155313209207828806409323702557635635839302113144745214075682897301530548643202,36997412993723163165631924589045123,14986323062073755126940559721673798087593699689447108381913596580852324202059532305395354606773636,2911754666534079754208972744069,4599946617810722314446661049815616413273789736628061067397984472567969656780048126849263495885050773656416886343711434118,30507200415569118993957981205046663,522114914923078459562547547550086007729446546689205746359089885528033759226905090393970951384138743539034655631877517,30587775312967424449863800934933903,140913745711573581579278638739268085136,28640030162088792050197058114069905,314022468416398081033993420912786434034665752329346719848146359851459550568546830514442722347388820463247757255222675,2572472061266967941204599412170486781252940140950472508765957819214364307069731971971696787304787678471929167660019983765,233962301564917944991317063940373489047,14604602711523770988522495107704217,14604602711523770952449714939274651,127620492198068285634756176174392976797,1238648569419262809781754894819240508468470029282665808236140629578788393474637264619967492001785548383647,271177440786321753299694869087009908128,14604573000963122890918333606110631,13045727560882080513620531455540520705080953712498487403944,777481973775809130847114945854093224340271169451677460275940604041088735305420199000800693322144023793634173323527703009984959917750457980790186,348932491227475346269392866984326145452,36347989618888102827630134586549678,69726994937087312035928192645700563882518490516011201805645774406506419256895050328050994215118087599,25962752021862662169265993107383728,1125538959511611326649943728169652744143338671090836914,252563705030931376127170446398963361203,215531302575405601540784089257597281338668368332432820,4040897443360881755720910546358,249914984625687902164925800543048967607,45037010345896952771540438239319816217265207960915926145313276716996050826675195916462232846258709903085019774723000455243192,233962301564937288689946673324059305421,4679299420362381972512988322716064940392077516973576240796124818799948213783484232461425819843914610010858960,33055370911573696915536971914294278822076139867421613441849160435403957217163015617220570453661050901293816798770447547213265,6228353280430229548010373537948634637496832002826939568554638815012310,4599946617810722314446661049827835147565599770228906486536347331863113789165506816960177609682587743107516243054006740440,204715715527662235232439632857025095129,2573210111821819570316896197446646840944618694659184037989298219815150820801557147247206244689896362478742466949041196607634254439898,138856393785606277432975218511308902419862127420893,2572472061267133079830474137512714265339411677504245426248937807488327038785966731954943653395522460495048419283413607904,204715715923878002532706965746575615459,27098557094836157474870455781860837,371650874001752695365766315163951831303093716774502992388920109680990883832510396258662334954678490552858028179297564690342847975,278644593320595867425281739901218278747926050733860478624069801983688388486633,204715715834702797046487874998929106411,27423036036831769076487460338378221,4313802109407110989300474309387511879446453246791242030612363918550510,25962752060549764190503218990458352,233962301564954217783582029248096380401,9220451074181039738352255998070936896741256961144644871667,447606166437974528901801482594923707482724822594568421091072648695,571203542524765946684949364304727768760511262191696571033845807653724328789484625958152399921026738595320,1017773673175377741706563406954774033830805179914659321,11539372932579622626902485431675628996220519492489362520557594308963645982397253796642001069381975049510099576622114537741070624892465311935136638463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 85189092703142622652095094861802138865578293081242447485362955818967281678901740011604205086354463949823551518097644249200999705569590385718709157234328563226423816652188517360882233770874273759451452083987616002279211619090397001496585983582178985456146575780269267068382856858811024492880158417397647091256810842597283934595518255578230966413808533698130450531073429127324852791904334466253562302121191457670274972194183577617661930040453082432508642397976849683818121483529398984090603241392493049290755769127006394916267576632759272755998452862838251718359757856623495465267858450691459402615148084357010835924843138354860948288224182745435435479338006363816432900651290353465128840871514816659602007284253944880472991364925222997711407099122073545912147331538181052115455726938808400561349955952450964720059857537423634176686165492156870011211864037256176738777721149026191938616687090650499011221928362575784808685158555949986855997055253379971739547173797624466794218270589627233643059909113206132904828916335022450103867307252578747978521100538907925929851648607651480615760732697864085158555955400850049893286868806006886430405198078677816544309921604742264398115117064622891792164459332448089272165325821017502103798549384021129719784455516412426735036244217534052370064962767764946528886875748310872080587506041060749200202966306470071675900059258685474497843999617284222213281852916015158491866367179774524431187810570711911743522694102214667167486719696233182746039425130825709537463662502811270217217913249971676458789047796129041936974053412020128581365984974863500046268404051566512520607865822746876709770003027783755809567616219563051167363309965076599310190314497767891563883304306446854481431952558230098635682399504161584710068065818881704833377167719467896697447581533606335161178756967985624009237058945072471701396528018573127638676471236206045546656055876448510767114332450222005838158672694537097895209542192287121072141031471719147328586277287444288107955558336682929688656334400750925465519343536828319791578117468252808041881137317474534975242256135291828007745334086801871794576097401792293354105228624093011299468721565541394169705183203599277881403812214296213552143963824862845679488265296962450703958759909496172313907230355411254697388887896533542524068700052303659217622495474425403946627665603026402009902792116014160641594849884016105496424948413864128124146703558769075140259190909367580315126018425056703603344093129081941802738745367094365046588823670821001239424795778189199113855580108557848690838819721328091725106967051079394599886651680947229506344988131517735197616111837622538911574306593034905024039936330999440796796970796605195148175548567110454867368363271655651252578688588955557394142635603089895833781674148876700954709023892725648730088604499812992841645229212104013358197810311703415615139212145450131490538535370064909101551757925779740087043733675795741901941798696814380444779554864849765725142737002150955882505662884539861439272687634332840066620436785358532624423839112028255718096277479581673846640345212126441339464214185228509584167839081972851891131862229528730576547822247093410655962542407985753498455774619388301320281513354236330227753449846757422089004668891399702475761227829773928157071904685088137813296060342094839252604927853989591125744)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1408614859934035965198057303671341430202700133360517885810253211543413816210602270097900521173771342220661894753822625928447625509047324177966593,248575858724876258672314448851007907331,281811183622982011441178835392545433092,371650874001752695365766315163952098317771981315121229389991723293520968563187940270340055078555794245043266954958073876948559365,106870600178746003567579392354559949831107299908980553555191312,2528847396715886527637037980354762615346986516378495532043339412462954532019051513783315580456774153317400488967019309281278374815250,32453915510861569230414072198473236,67345193376564408498673356041037863806380439855608083843855456510637858022657875292991931313112644238044071208472,265862394982954168886102676221156927002,289786876145964189709578539635391997468,875470296023690603337077613609163003635685504832145675377007273504,285804709479109633116561196501484119585,22068687892321207279888501615797795,3773387536591478903402006685221,112906711155229565046484294556570112137234322368042,2047303554053674929169544233339854224270892,4679299420362381972521940565959911286179438939363159278911481004945474460801378444830581593533542180312950389,4679299420362381972521940565959911286179438939363159278911481004945474460801378444807611264856894305510467257,12683955030025220979967735592389838484521384690744493089640754317650687585189657396481808494864067,646599754847901400117432867829299281597948022603032312,27388192150634688892854760921112544016908839220021358725884664295807133519,21073691125900955416872426579331451378392956787389329795119396645859865286819086240814099681477193060082132135980028733269957,75731369440725260235965907823855005486733829440483789644572620,1263243137944692225975401046096652540422097,12775265998220678804257770508992953493184820728499219539923,3843428098839948313570903479729876752256972615735379178280594266549322844364164168134171145282915925118430420397428156381,314022468416389122055024685248029161481488507173183429506896782547132936579558308749368009783675239200466654768244719,11585384216543341766510712952986933936136686645098206371559747911960902897552986523759604521887798209481935848232756120172463831692453881,21073691125899752963070041181631104491621396830729247364139076829607624984922510220694691143654452379385705768333368524646394,23071053295107935352777518716269895195386608557596351410653456982625347689894457223165,851187219558277299089679774773531195119998400520868466754325467409703384432447409328884076636383723235327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 19714619325399095619913648254052131735004785436519720425019128995091522366760078397790997413899473523663262191996072246857479565289958380433323188330043208487148057968838521281119859089652793455443952325924057595944194482649275391827588674872552568682557564932311834260094987009271676395119729156154636325220090616824687660822814042577123085730976194309707259595061956808468522444226461488590296320925024243292968713136632681373699009746579579202042947879999150529395619889057485732560241464398578404541808729616813222000921174821269535194000481881333578531757739394650428770904170992448649156472210182972457219101643319638773412742368168584874616943763671204406988138917769985988759305599461430300655681525022786241946328410928428314671280714200102729904331213481158791262022446824069670269563167228837055734183325046224387948273042964337068235797456755866692304668429465775521922010957136369621049440932693870153006620451214103392580510034146504515360019142558343031015606426124989466031810830766926515988026085938482710134654913027057860196630651379497131810928925439725681617797979603432823526705013403897990027849118462487332291529302452583697674677448579197572942885066016238795579562738106121248741531640873178528045399529604129029060065721412734371453757766223370811845292809753795459525863746593911245255419627883385080544195432033895117415912023404538226938263481807854747568908028352862462319927948921232195209053827938765394736190613193327122648055966462248201798140449155613341877098707114401087797232572009784731406996620429338138258729355019601135029115240151675122113335917497010379946078979901121532044644244575072186934829868150294694895523115135940402274390980093026706887780665941206524018302304334732872407987187468489944794386609169175016900254115701290453320122962481061105256090991710936455648519304593045550355217227616750748160440283220871682834175915624655809267823260211325968016531683407764881230622302874703825703303980549892817696711571811969435320118067557935135752851990498271184246298364633730222235666548669634224870132180006111756247537672451012210657244550697499988655215326491901226206351591832913096981378285908199928868606131517967689967222015724033602678091397343967010221926884427548685914177213963464087042835964180030730642799016473468882668406254466064579248211886215430903060350713694290633088251173909547361980456865163916454441673611617746754454086481249868453779279286444395736415010535181385862762310771758382652187585667577473461100912888721356871195085012201025947965539096295409238949595712194656010188267890158915188298254544248439621615094371674237668082840548380930469697576958867829618034691153689611144222773096531990485533319379078644321353829776166797015320203369789249433194826336161576668459611162201381346573531834266948294260455192530413426241540496689149195553816765547760110582878280432595419663578047728037)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [343615579333458902830439810956124039330,4679299420362815857126742930945140525798677086341943408580456386283122962561204928920756202666592603853662570,24345959509688458870886119735769028378456506950606757365812773596204099161700454279532,85080734054259977307366579462151874928,1922029796976808777469407530100312333363573,81323424936647335800515210198889787515599072246250631676496339694322768411010516491797653683989711285863720954230,24502874080243907596768945455212921,75132985254507524869315511278617451687354267601860733264996730,24345959509688458870886119735769049332005704371213880958273635606736478452420382730620,41945241321511058780127383565478269,314022468416377922510727627217117251560254202895601116691965481012356605795310843527496591924268813010212138436897152,29856974723799896870402433857530241,4035079456979211049259884033327304494331445149797727056831807234357477444101792172684747703550672129516065941395718908290,492563410275782598786606937662024292250829902024840431508668457507825510384218246361268452095695098236512227486181763,233962301564917945138836955728106531204,13560215024860265596188939523917749492646130808865761536393,5538029581334482064333055738825697578449893035111556371715644013137086677198096856149196866193606559874679646362324281738,14185327923603413668191203058912765165486566116556662562580776529669844362430461946833428751591821,21073691125899752963070052119186532933900625560606024052099897922119088504312840719354202919007612746959454737657032853268879,180786690887019920381739585985157638544,194755084692287407417797688561423658488594925234580,2177973983284185192088931761632634967271829,5516518345920857878089835915673,80356661767205336419247791762621884832238187176470805066394011,204715715884220399208252957143729351069,84776730046938696971980846140639459486599932553634,266527739286263404823289148046146546083,35374374528327423139978554136734116,353595011656118440685056017081438382501,204715716399240931513455381263373740455,265859879706664532434231938141869582761,2896563935180319389331789792725976390642091,25962752021863400147113133523085741,281811264772426257750606972362654230959,25962752079892577250287489697753520,204331044923993221895825841,281812643986184035304298413616128076210,1889951265724515783571196532020662517598847762359339376033129491594619513314224589,11585384216542928576241158247042955774990961787622068925852839671480712299212081711044276064121694895132275236179088107499803752131570175]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2531240835453165894301892751231834812280964232673933355735371663804288141285345177236855525851290633910617741158379526239155525717601288983903372051999918231920091779319062540110034784971739662998820818172118841977304288444638144487729572863300565747089173464678327795383510065202040284022159924326824110064389370128444185686480154216582389072990011024020482618418936952704387312312879803400521626208948532026500622222284713893551080773594043432703615057099646155880814867643130775788691568310094052999349573336954227939802067482889697343399417693304213759442143609068901076070994406931149052255219061706619988806411802868021689403343685887852512550616420390573133234774825967049413238210104168770549857710720400547598684159806625103776993593799697502955664690189483935477788006748814994607219119759456870038347873662557532691212018824620263383408761223384645462427566649140361754360348510760693802338132311078452198093029583603181020029694774944467123563636569741688078767602341017370307028990335837651211216329813882960327846388898157288938978331092124845429960828341148162555836942601398637364242198945658748777361255749190234366897427222311004709358996592601308760275016084170834924758386657031557634363548717183236403001412130901079260306230543331339844429264219506202153166765712947025574645831950698886803009855558735831041978505309318177702548770457660884536635992184265943439345552989379817035455633974596369821650373129306139089320558263272594558292478297356946846294609319517423735611675350101092384172282781328365896897131406373208598675121391341408034710296207375554271235370689120282637502047638128979577574029107236227990649866908907527856174070405209368452639641781253068023365419360950276970462193475263730922702893100178601687025504830954462361482031786472657585736912409853968717945570739945670993361797043015095883650959654160026149400825289607794084969064232968226640592063929974848102519765330602807879095039501099347515349681043224767154380418925624932233838079463979594394656259179683606387363268880567499668377110322250362729219813323842204400757659181310141788653188309129273662379293391535271316374717270624196663512241850973271160031002657587645227025549234937638804533679292097912049615819406454917973215199521785973781995624034184622517792741647793678685242999995826940815188164798345672166662497084502080674664985420428228016516492468684256533707586438544931842541114757434643273750228859612285204341501730453050225780729493482645201706987934608845953421460443805352414551890398702135283092340073065993686669803224112499793473276165650224608158317421227944429220479754889272284146275154378265933164158495596371405978251046722365241122755573999023240104892772709498139297951582145798784937803952312575378722750558443896298902909128164667885616566284514695188374525734028018158444407545491841576242098907693985839086510107031084750975387984320183553885762128146847201658756956015065832976)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [249914984625690322525538420797535431262,348932166708926524136348511668171516512,25962752094406770851582120098277999,25962752079892577286333882392652400,29856974723800044444355023265507958,61873882743110768079272929775055310440910392639517419519945413,25962752079897299832960737132456658,571203542524704830628966156804478353925362756963545322858824885880117003626823998600196489971265301490391,84329559442597842332213735913031540863792071057218713149894238902082320029844283068134298061634093369334977800921,249914984625687903493091373850136685274,271180036964486971459933571157525801691,303082807244587406208585174108722178780,271180037053622278704540363029469735645,676071992231829431321462801003355516806486410846638894800786518315676405713636537257108449868390731658909405026200286,13045344393151502629375648052403935103113195273800278682335,1005715116232771188297936721445544527550660590729855534650091651672942921059569298319744539510007973128973,14986323062073755126951416113571175240199726893677184058065584727329058857465908761120040539138845,271180037271496099874416167852996045600,2308629783948027461099356543830505127422766,303964196549725109823716699464753352655099377362527541716454075531199137086006838481160311764008182255326911666270473387052739383,281811183622982011441178769421579332408,4599946617810722314446661049823767043795309729906345627077672260332266887014860581233411414547197387443657514605460171579,1005715116232771188297936721445544527550683628396333363904806551449127270230566537250771253606907138649009,3327632183597052304353676099209710304784658724074310512510561043281058494934330290,55467860934207207891810486264533525525179475646723927429908243077169778255600303943035248355500668401341924748214,122767958524508201028651539311094536160026307034744011518047985654099101037498591688608644187892231100,44866740315003650388140764476713922,79971416676515652604755572058319626721937840771839332687792646290934931983567984391732093387760682665767401008075,50503808811274763034152634394267443021796262220460734960685097627522662212522408273664196482831050160935362524287376766799935213021394480684138954976525286887238655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 100680473980238992638652582620010245545602138870555490665761293220625123866128883565906823981136085139656473615768007970855533713328942644424628773996342769933540713478130433968817248361857283293144225098991834881062335613315816976613987526946124068902351154892483684557672953157402077929222802586881697473215815059222578828328855317156568631767845498503336624318186788737129752659906663032507346644048317224006146008152631903606992534925975155731228671120790051157554367660907878961152803728928731002727040019608422116147283093467650427848540833651778295625800598034710615274311462996341463856815425732206548210523677243468762979612987163101517564294337887634939181713427513750106961088711424469210784781551306811586801030518151191700760339631842319101192038271721840057984847916553971566631337834864822651591306989217621421216087468029857465845344413948392716492379448060673975110768984639318869780062601505642847294788063694759909997828300932977219707511801000032468813590635956571570913470641258589791006081564874519459764096851032741121171905702758128033431291693253085328945075109466504130733668273087151198508201669411393153431275189926318648181521274921289110122083492206729607999457312931803631329562276921794532743213086316009424464479428001925670862785646773064465557698857683256928036508014088481659212617433478193429705757801289049607193668144727189104777081538899983783422620067890026639018696902734650121536767954743879388239955216055767356676599827526546585019697721855787120165049526058920418491490027549511593392438235377323440932123731671978831833375407340454452770593051959847595664718756663286421805687229529710247768843900833634610243036815012182819851316407864217078545603336377838016940462824258727021511787829418768131105254490216318243320041582911510980284698865746982993926822781916501854117233566035304964511211545331587967178122148781011052194704163134550865378123917790447294591441044671457390295869986636726017463244071396036883615778786781642953380431120013461489187993958725717062737767871534901341572407560921178860229615089003927621664650101344080922223614244894820300481352506938148804523359018158215811165283197083926640350113042774866852944575758512935907416810084367316034902409156022927928108911806755336066169560610810664525216179803332508279120159191963112940158704793507489476857028829041499869290359981190645999335879681038479639629434773101668756248441305039945907890736759150594028546659645463495491756782583541061181878580923763086444743263428335262787380747257071156968353008112968461872556521037623371776286588579812430912843200058509195665928721333246384297452622515500273339491376865165064463784275266690709177142761552181827788904891329591171633994255964532169415946179319718731591072071131879851306323584532082275689005227601642232842284029024724394356174563888217265710602017749605910914170557663460478951429368998025406261)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [67492398958009234018604640845874184820915626596275309469899420708892436410004025934032573205089384216341552147536,8238818232178861574536697622081900769695011559258976539853550810504748400679685022416370009969696684076281123,67492398958009234018604636866802596664126231473687354207604625404962249314900618054997575790257065739024645336386,8238818232178861574536699989739268609627982467288237127267643025208157153003949423333509038552284276671491565,656357158107653553613541366294937162371964748758383545598828242302707458155398782225504599742146301251671409345801717,37104338720413969584117443606539383592040322869608338143945415836924313740118643767555469550293825376175165938864453668941311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 225742644944701889033432058092495516849634612726899933293227144403970324142296411951606136188652932935920277811345754840610585753234235191835792474644432664111234534022015885919722840810132876101939112701186990503346718050538424258716992148244207331371240637911653762070815342476998196501628884965110278420552026187238488614318899557353863033143427935769714351663697938147048401275810362392530849842115448431621023515896769355713421146498036002260318376013211750739999681369113706513602330790292938517142474288140324112977751439774773627616842537448340322085654452808426681806387954448437663488298976371711008478487221382432512107151562610119126711553964856688442933393122428540282937769059819777744016688694258443460764636580146721889075075458585883565402743893565808073177598398836793031934957971489904066547214807119450928899748421604368522011956186521491303111177139308546484955930341690987054206819104611864807701349659250705290468986142547586422069450250450021784283153062006401257587895964191313168349751367310314727344296738480854293930005226388247155721270138428989314779071757393441408669860851037686621757322387451596034189177603354362543176048327079483006063378265644676913651689053181515619827823005329626457217245150267270763968666179282454735578473784643732616900827927586653525257538166593304081685533370629065982420590619439200122341538107911833883898199004623496555812565711919517796624541131984779870274220702105444719796757098575020896314852297020385955332984384120634245871480192539873007725508669686517287307089398841430365284317078902495594442875885646637508293408556649001287235975553929340486765398549928769172391287841173109444762913960346990413362734230380388985003606695859168863531248451924461052786812203452955296576068669528953700195184390478351304075375114817242142598313720887454830910556038813128503397528576602961606119365254153925053742662311935507623145298908328592884654366808683850791849938993634018570193287077472054167628527023916565382377538750642965126500614414015995186718969048975706748005897617150972796173045726048713519956416901676429477861051754567121884746134817685283592715381816698830909603762266935618801096948262487971490261360006837377127948025201500883872055272844270760995995146015487797754798600713667076272918324907521291693966590096220814807651083784968475522741845857843725228270021953191827954661583731448070926621079350330920152690808854029929914459687189719852630741926583887537598407870048673371244170476204280564951123264696927134460715729329572945728005767375225654402126575566376842241095956789614568933297654265503462578724275156880846021820178844028479337424197478994017275965446764055534219876349705202198670219552742155241824735387676063223516652)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1005715116232771188297936721445544527550660590729855534650091651672942920004844363087935792232628989570596,150108592584295851054746022022247225078584651222346752164036911578789923142152746199899439930379873923,20398958103415407230777544501994864914941078366444567724952822064430548015123295298994426153378625374287226876279687566869973756540989080,1005715116232771188297936721445544527550660590729855534650091651672942920004844352206865311744240342118150,1005715116232771188297936721445544527550660590729855534650091651700166840290277267629540865477921751543738,1005715116232771188297936721445544527550660590729855534650091651727389429643952344706610834072463208460243,8239071324428453238753311439821815791882284248397919645387742303612370848680045054880221988534970020844908543]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 15804828540237264554528436825361049255229291687850687886135162047129542631044205285888993675819578215862564868395138260626027492877715103452504492160563037024031498275947422177941670151329361174830111158234646522381366730552852328104541977606887535206975832358181314653210661018212335042623276039744195554117947613143825387228366924842084940648516804356450693894205587445459573038037387130514408339300065335726421252429076618654099815500615514673951454501750232415077863293386766298075024541323625067699041604923422052831643275708882358006397712815263335940961021769552125051653607911035239223730299064838595115331586981533506349904931588228848887713467051072708653446362875477851097419374911924443449040443839049443750002673775946851683065514591880723108138933890949684828341362993841862287967854336063018754999840414064054609606234807054390392175207637268974148036116817166753226358972087713215097786650720478647046655575813177764896577942893424003060226443638430541509612697291847760191941002801969989892697783575162367469651217665589832440049956777372539846332493623038876059413351664831830481008333445705195514987841890291977117867550367675031733822787577717822646880930860862945258650771110142576718220413757513379952646059281814238893317291123781826940570941774352147768121938696527769415237204024335024855565641616520960835076946300435562043313456224808678128985920787881698051213228737717678532447330737119381710047040382445828760945549316825707495953319779498965948366836603122135817965785521959917519335865112277419222755535595421985104342510819698156403010704672954685267215561075673956589206543677927761380841669380054837411595562676657865415115854495795829115432724142967136065579077413376781555195469629638278997810958101197929659876151239287280021452436306064124513134279593605887079423462077612830730838160875964351814028658689682681835272638480479462935884904976587918019759148434026747794424494915828439850805662633624941542426751077838657265437215989580278203294394240168121252164093868448364981297186964678983068542280957423650141331223368739015104988037540991217416391565744602102865464855750301553361835469513366170568217041638467371991252323022714477592448395758081271657238013434585187616813138061593250360298281116420898834292169551068634562421274206641717237727004918982254389670523558216831851506992260663053751478715747190451668735265752598076768164648157270651162619236407456649709571302748350699980699602039253983937440640353055355916503356249539348461055303267084479586698971054158447366556435600858603337471621314039710568552806073064109214435404412590440315600544296490199019226291971548455833067234236255218392268152372535402924090778725998374355001227056225634832491883336382644297806414386990578102433629204806281245836)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [122767958524508201696525478692083072210773997891828068194591266073357290039653851587752113248418246673,23238356625074249083453619246163754550083498015,249914984625687902164817711947063210018,2221504870350317173363283424782690040950819,200602340649638467309850074452056441200032125431847,2971918885460016952012465788057741260388708312909992102587973795527042299904569384,571203542524704830628966156804478353925362756963545322858824885880117004032511837396222264183915567755305,2971918885460016952012465788057745279741218424878323394136620948031829968778866730,4679299420362381972526416050099129179730272859065702323986885807616283603947251977038639502647964459348373547,4035079456979211049259884266869401627075638110806867960532466000692958563938004337636450826483127284632103068794181759021,2743954517935756754431923512733682169902057921203110119781089795330498390835597729526781881099452395076698930087184150574,492563410275782602614395924118312156320677530011599227243828536727026161052798669044823769494745312248921850980184111,60127369418430493015943232677917991944493014854394908128756987029908882409008642337879559678285687085360096587824,60127369418430493015943229693857127029092577827724129453763479387979048239432458774230213783554156091016938106929,38332820851608633118936400282412066240350395086221642985298633808867136324854636267346214214374721679452838932530,40888108580347251213072590719665321259231238383101077672557380725897824627688814726012604973528024292917793370163,3169281252668854047483320348724,22478475410929719332306317416314324335837658490495878101246687603347442817725216600283399164214435124123631999514185885134901,33055370911573696915536971914294278822076443424264647919114413780459916461755086099883745283269354119833505589377610863980598,33055370911573696915536971914294278822076139867418899343901777739775676074289686901515444959959962841121772246444486921662519,22478475410929719332306317416314324335837658490495878101246687603347442817725216600283399164214435124123631999518585005387832,22478475410929719332306317416314324335837658490495878101246687603347442817725216734109664377779372258092263791484318823591993,33055370911573696915536963165191238996955929913720954303975671063379274754303218415175617198693528866883278246803002634645562,492563410275782598786606966170581253305131605323077030913643178522019665929322859156892249294834967800179074193797179,33055370911573696915536971915328905692734378904634166686745769314731823145739482229184720390622247196846579464022155325452348,4035079456979211049259884267007922063305704429757956320706324332605415699503967707229698606941523362253013403835153100861,2743954517935756754431923512733682169902057921203110119781089795330498390835553128036385063291611840438296958345941200958,492563410275782598786606962096509300636159432786185654094886856419082878597450357884611350586072368273505661827002431,33055370911573696915536971915328979026029526975777857882554991172104855523485072745682400080770749482773113593686708528984128,4035079456979211049259884033258043778923463085733056487965887219001023273781905718138943726392179305627293697205787013185,492563410275782598786606937653569797231868052457648488838022880224810513345276746524686601760186710154299658811322434,334955385490204681937490663175498311755622304834364028293590062906558633193437415822845436461886794487787972206899267,314022468416377922509392480482053426745516322060164361752307202054898078886256964807067738864867632188219560195895364,4610033531396999289925459619513128004791554828703808553039307758864443782299571834309078449793389247503281390464121548869,22478475410929719332306317416314324335837658490495878101246687603347442817724851224874066438484884202915453054873254802600006,252563705030937420756178438757539033159,204715716399246984997026656185748172872,33055370911573696915536971641722316310240303037846855012089703134841640735116991478780859438644789197632654009518355501920329,22478475410929719332306317416314324335837658490495878101246687603347442817725216600283399164214435124123631999514185616699466,492563410275782598786606937653569797231863529108158493370171777266425755298032805718770108771877575928577504686747724,4610033531396999289925460186978390065791236176459840773022950881324391735846230382768741558375602881044059133518897328206,69726994937105218101190107947354463960023347263864342962784384014595305413876968579400306781758861391,33103031852387927499872723498971216,296348689945574140288227841186072373810432578909483091,13720589426028859485766716789366274807032731140670830672254196678859095834796941970787884030684503112318582423378692372112584593121587285,308697191981919742143193112836274699919468146713818610342439864388719489793573485331236817492310098736169117350769523933478760534,18173175325102370135725938873678612174082320362551038403996023980457551589803897273101500381952396865458229528155141921910741638687338583,15253321441563868768650743333377111655385567110404510292406211689170590302303898571802413693153373,4035079456979211049259883165501086230356376875873579847494086277056921414267819425368828020845399515349268021877388980318,1089025877970854542765307490289931182682207,116206206350159165255548854016059715186790645919617076964939834258758933158033710627657250153188569184,1263271719916741504847717972698755879940193,287047691676386549395554064420599624938640375645843118255001187233900839158748973622332094745568055418498366746310482074166997090,21294430418506025786934206514259845258726553107556761010810979,13045140875029374798484305082774357634208591039483286794340,34014232583082358616608751840467900200392389016911309017167114818950377574,101234053484519940934037237459598956171110293419481128781906811378420560195600928643726500297679547875179814685995393613060480939890145603688,4610033531396999312323728194970268261616399699146477212388277504970526698896399963827580698082414153876267723002969436269,2572472061267059687874762221551854890856420548816254355244018067896116922915946785624515883679942807177747531013722058866,213352858537415744389747911811858346104,492563410275782598786606937662024474405693988012417853617163969037778008313207052329681116156087906435066643236368505,13651331164623186147564404235758222848681461179527135346642659005684523448992803215652932382273660,109644454175810129300202386262711023873105809376029998649086642468167679077472809485207320422738473086,4287252296636135716218470123648855117437468476662033136363341857820776349570592463489737794456034140179547733520275321043,3088971352065444109344824665886485233389458461334959932285924890089113347048046714403837159437278086216202205685659098828337433391324,172635677703364619258934709318362159416487549586250341877164841483053175436453125470158968598529063407476074084827911914296291552,37766060430426614544229832724332068267815329286117316714722416248096502814904682315753228656844482661113170468367163115811047,48253138119925992215734015797704496016408421869949168735830454472854105305922330466226394012449449061125973979388,523346227616715787038331858836550458381286018735215745656282396890811629628239959986031093713040819650123695076258083,19263488963099037444188093017803524563393654718807778591410192325273349338782720410614797277989587503659783728223316024436152691457110364,37766060430426614544241032268796008447979155554897320870858396543093264167950371643590762759338560021443487010754929843351914,14317775396171657781831735857061711411312898420,571203542524660011363095484260549005805525885291371417958433672519770701463156116810860717047556057346484,1780226579303266504468600822565504122656858586945300309906921626363363674455423340437545379101448353698335030381081561281048839565761,395289707478433728231293114455780668926428004354412468931147807073388097646926116813144401016424980950382134708777433,1780226579303266504468600840926938355023439434869097730749671741607830357767155386593974045573061612230319570743001573720052675490279,5538110848573544120140143836813095142759807976112742251272256186101781851632991012020653022872338589826555283048090415595,204325178905745573389178361602451946589519637596131774084697008011882887536386671508357991323860121983199065706366821618298458856496056873467,1673831867731322484930051571819679850106183931277271724659516873680084590134545330532030496173844726389939382677245058075980509463406669308473855]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5181232986469009979513056952366378260691532538523715625733275859265990990534618535410625697714921584589116512312458683542181985640006998780635529360505093524440889771402675841736857949594566928363444020372229146102501297088531988416736019123008800141326003668693999481236567919954518378410744048291794666223211129525836163123527962924685856329416329791869664595100339755618318463810658658526984558916350376304882409872525556318957082912050743878015226656162872610456398984312964793890872406754497611293997523962156581961882573684832998588659737332533135076338668945771570983644159089523653220392543594183924817399867932862517299402757461382993298830715637723365616942186766409507106942316377225511026471325547793723002207943889424138484893834694650965614557762933565013569485023942006662876655915089228897956618888269610460505606575561718354284183812982610093415247673023423817726333255538526391202813962892218324959360125588257671343301640387852306286638276643347817983107092619947079406882408336196656950848348956577243308964927831392376057315194589477015613200637890446380183158851834013479991342050044540479453359734376051795679879763886746507874822455759746165333208873203411413982747448661330448532871462263018162765646920575761549715642964312387817877955744773677543928202570369031996949529080493165731698339841163425603849588115697538655631536488979463097960749922330802896813902665719045870048889534250123775444899298200840760597414583591915015812043521881246836361286202103650077581792791669925312326089458160673221935255259168698518659461176132169389169627009954008202623130222284771426010637656561181519650565788513716793855122586429617272474384477652417365007562195003414175941925038803361837114934750444173930931597377510188795952884018979955316075322669557326789380054257578194866743431035902979724019197452839038160502624877283011359079973945541286471994218491808144293564511333770762860367158884407498579110171555257458229391825576109856792891461303638284864743575351799261714709975500983325428097864253442041695847312213714858989488381113867705127516234506396376414091978606117086804906250371964187669685134727399372382931403702022380752765130745227709135889344976701878664683294472558651335601540256635083603633209479243656265379921012497604077000201408796681884653113845430044894495817543313755456848740963096756844749162898681837302623811640817092364492284961088130204186795208270553642606994450354862336072055481877416374681979313678657608109722319835067095709113617070502237683610567178848423512382112133745479903437346382373805165365851858561736397681812060834952460936511927962467303139817901306972472921691054961962316799658415844717749753763231814878528822683774899261533397920607011121716858496334924292922283260186795489136892080187120850572537315760367040717828372347971976070073237334502566185540618764742810653394521982788329706042390913043073732869391587283635917345329026024818436656419745594622874398534605373662400538972676272681702272083879929641857427511725424960583142263038433418160920733453697782196360067122523397825025844829920042256706277723550818255810770293933819626926565025158728264716326949906513919915900748)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5890275649405028346647219575282643272376477783239073588418182836076439882024021598200196566240372601907163941,4277165383049858740739671153266343604669959850659966698808304126550652614436551639202381449255474216647117160101256999824,5890275649405028346647218725157499880210098493706501976009206083485375904352172666513397417934663760801281010,5890275649405028346647218725209378355685056289325209949276984631868652937322360132463236312563112578392372215,10147649648772589496544425657239175999640086567542087000553753332060283112570966967854302591337528482440950776,5890275649405028346647218725157499879657931811207048706483776568093404205509255766750721162246961949149606905,1146398054185016986569031798755406894416751839734065367969378264865519146059358127307566827093255246378685350625596607710547312678427968971846655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 604048331224755196750816423359110630771696125030776738522923255148756214947478791044304568005424965619238172822292985037026544219768704712190757028489788479306335233197431664608203399800099847843147113909761799728801296183179234663798772094159109336488336780211192214370623195615258452670310828615617780722038681339640230143343263638230926975784945773637706271294178988764875120809631806001967443031332379737450401761346972246568611173734127594790019264104783087492173826480696583548012995182956447868760109449692309574621318141045092306010294852230077586817978399683790139155231119654289916147762471612780425273628918630409887490267886177818114483422872919875373208315803719088563331171214455110417401304932121664704560459018754151753944694017714530890933769039668241708827262273292528235712380404472850786138570825347724956502849995568681281121097701499516543099218690526418150149113030811836401932013204738990269567444574831767393350960152526190113543044397321991491568813351157835281237454549372073846558147194403695702982818777712874837248874168314395141730818090005333134035940947813514369517269281220400646239142125418984470897715794441979379752946738708909945978965466838449830822690836678295422934553175741279948668743459177322827830265556716659655058064388741833795740984443614123959461982269501545532078485339067230086466852449721174760723373637440128872362586786701994661775629386608487511945673699872259364557219671145443095678422177344856984500888518184960226060121961190335013622476773052267531686004306840497462393000727615453598918166593338115509502564749419550300749378522867666674966147386129065097886240881856422384028036256989071301360741908759590911934212344677941412032548395869182864476356153584898672854706487645403309508422249803202920326625694669730003891196305055519934631253675381151894113751216931201543726448858659159415417555078712294630448567629878813507084206732070341514580252189832374576679850860985997972378131814657863908570524767054492387819531151415088942356126042182020867176680315060973762864176012164181271210795564233682502891804351412368024125260620047468919556862823617080274369228893527762880750187029605937875965759184291931279560659636235046029331186113634009688415705693679059780925523462493935985072389016995943604791747134139884800887932388672451628188548119535992320820542989724061368235278539869804292406026295113612882330527413727321457267682554612857565301279064470243779280158523831440136589203966937390146821256812534204353297418951997279603692761958204872783583242606225166662673160654084083464457710370028913081439240564347403832809895527370072999082254695377001446888019181519744853011268008802593778627290057004868539547070354595774001165720287792401386569967486521759994139058275265953663953237147077401829985378536)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [87771946927980010906565443058201130365123286997536669211778936370798042052463836816175902416049386615,13384332785133072565128008302222630083220761566192708583253930169982467018448548734151124512420986,2341300877963919657615828588600906279728251,33055370911573696915536971641722316310240303037846855564188970958086017770205459938312366188723051254629767563798637990491264,2572472061266967941202412027926145156660206715285679161257559519842053652512294150731177599213992108591947998466387588225,314022468416377922510060037554789741127309709216511996488851265423521452239474524737154524217843113055401725007082626,314022468416377922510060033480717849166740418733654085903279531555550497482815743844233664628218317869487225303053443,314022468416377922510060053852569582220830641344577116741501604590535802594570293357959550102710793993891887263626372,4277165383049858740739671153233746055269868349474763712775173946471313423083211762231614557073962944016866817254602421381,38332820851608633118903815167549975593990057959574342502326340436567362234933956433591368562301952605128847635590,63734730825571101020867692727353290940420633962058256157486325929113665919263498555160780412311339553354948916359,38332820851608633118903816162014323204917732336620993190915519963455175190984538800796744875597978475405913470088,4679299420362381972522437949904723954875627810882157165815802008571261713248404670088686134636541612753269897,4679299420362381972522437949904723955427794491736105878020025481808264229533971064868626524690663561056334986,4277165383049858729540126188663466150586168641509091870379007489492165488847834935893329705406766905916956021830904296587,233962301564937288689874595938543907980,233962301564951799341646976434752730253,233962301564951795799764034488533234830,5497681926989374117619682402260719753084131831166494836860481849461358947311598042963388767255568551676385625815709234319,116206206350159165255534032629741672063966798742064374208770673834869242039900463918938104656823071891,233962301564951795799655928293380371604,281811183622982011441178789212788634773,93180319860089027177991344447064034502602362991768,200727545039833596032168967220389950617,434691713674828207443571983428986834199730394862729690171834180586051962584145420809896397504016778706794823773435039,522114914923078459562948138826457959472917208012737321353884772460697925361609930606500548818475641642761891226956965,38332820851608633118822324277594412432760570020298832573029430930148169110260652173786254641312508062124145226934,492563410275782598786606966170581253268076326080056950482991201581031763885310314638114154938334782109086805940876526,60127369418430493015943229695071324737650134524493616570420175812158331471889166175799842799806838670587773171040,60127369418430493015943229693857127024569228189444017817009226070762557123824049752053062431640547898248327706006,69726994937097757645137470313046674041762471497893479996545340200369844952114327957452743856665769376,314022468416377922509692869962230262194993497725154010876005141579694858831340439317513710884656606025508638681052603,13462183221194066286242171847730200170996240415365596886461,172635677703372007586163477404352202411274775429936046550137228160222656682314621282592335015071577057986109769285706006984242677,63885037550868626180566398648720066268370320456430121521980084650008563119745806448912200926761658672460660323839]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 142133117251547827852952630649673866297766357187865217365052202273987739471982136056698690329740699845582643048761636286697253817898711021367324416400938341299044113048496476471051795435121314072193849379575314924254675559535783495354648329046109020507167836864308128482042043630918690324255482232005957398718310353527449093749193324482663668761481543418784968634739410557551148252002682736463989635942074372732153616735655007010281368767701496486768924258232426472562567418912963690511845218604499712092283823089659587155399141434076889938159332826246449312387028074398633056887852607133266840403969241537041054591773100183962856758114889592053605628899611235345394802951928761081362078120642412393306181061695175114698812673384685049301471420779263098449279430827821079481288714116113062739879195067644859422336806781165785690593127194140330029011593278529957147963192459647894539768583452910657412430961253679866666494433704131699976826253312028404776641298582798387710128459742459491837685050335243122976763808950099207735931026488666867430808265521503969742082199335785293690117714258212058556087094959652535110846378863819161670656726420579418381252306592929995033177043526005621755219269824117000796112832294297119503390899287354147939242249445601788840580311279260230428307136625639367985172107057906565192401244151978264457593190055613682027401633542857257125215579620790447431603788475558773881719350120934642451067435945128463847732294577085872446101214443841029972131235724287178737287821790359699814899640336064494981855595129237328776002399655005996183605341049441020550095378104144558816922723487995735624398504482078967469207607913843652376161784569565597359103138133311661572068652138607310617386436684426633211079268783909795961286216926559637937982057772585318532931671769785361459604643719934918663550236954478865362056636935189716072974942403006554914239393885099340681165068411432383554646426878329937630040846826889873711943496229438810601182399024993419837682944269327044561158166550077826169444392152813038883951040895624699537030509928084247280826953550621525524930683455805397492692994528374471704902003208692377739560631559064973873147732396515061995600945292526296532245163626832405885544344487569150313284259326609784703979930434180590214696584799656517911352969532219066236965704740901207933004922837191039869609746004054758103096834354629731068439443031327359612303621333625648376634821577847731480219435732231597124591517034825453242572419852027603468297642709133855856778534681284577063383021014447464772415231709472275264691634490776704864238606074863703971146946912786095278164318634216650732029564437404521538279785712857493106132419577812635797966463180979676180373610792906879950857911135416075076895281913891118498223085969951984822172493900277103442954659399191089073897018735235829352085107903203490051215134719893224239500194711957066865642098850375346511434410713866532608109256542520944)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [172635677703364619258659435725100577337001945062008853441302368682859032064745025424655124095214329653469131900607779360620000809,233962301564946962457776901598420678356,4679299420362381972512490756542286675466999646594012305458449558926350900950160138178496512048985991796602583,1916619174420104952083103929550612602599129,58863215814559288182033420351699170610362232525135435629356397450542528222,314022468416377922509392480482053426649174589606288036438257098179773801351255268590237694069750133603010274564093663,38332820851608633118822324277594412432760570020298832573029430930148169110260652904042132055601190704017928468192,41540920372848416818786233852278497,4714346501600092891179363776226,314022468416377922509392480482053426649174589606288036438257098179773801351255267260604050092761227290724269258028771,38332820851608633118822324277594412432760570020298832573029430930148169110260652417185073405446836191690353653476,38332820851608633118822324277594412432760570020298832573029430930148169110260652741703627063873472898455780308709,38332820851608633118822324277594412432760570020298832573029430930148169110260652173796158161626791104323338221286,38332820851608633118822324277594412432760570020298832573029430930148169110260652741782855226387737220655893034727,4679299420362381972512490756542286673920968020056009835574881705340352674592364856450455573193493727078889193,5406899704712881237514590158861788165304470678325793018025631486065722213826045006263386879618726219617562537605810206443,5366552050367773290801216421799241104768069025312836400637652433619774594732031862597298670973724066001376550543736026860,661253249304096462914176464004812613578927135202518575729080328120928666647047812931634669928352189749300652247463661,656327998529547153012641583992294661853292167793710394895586791445397951425610661605207886646491575294199823748675310,655096685835909825537257863989165173921883425941508349687213505398137352521159738579064120782676970272270468581013231,2572472061266967941196943200108981671110038238054711594502202750964102215460399892726991302146797294123906974469354272496,1414231471745962960962729233873620468899973407968569466508668368240783210424541944449697079025364947909372130823004827818881129232113,5366552050367773290801216421799241104768069025312836400637652433619789559778002699984339596166371479167530770656626063090,5366552050367773290801216421799241104768069025312836400637653437956052255870158645264764903739539203320544945746452002547,655096685835909825537257863989165173921883425941508349687213431838351391092299008569590556417050466208682772803991284,38332820851608633118822324277594412432760570020298832573029430930148169110260652741673910456383028270856084240117,38332820851608633118822324277594412432760570020298832573029430930148169110260652417254400466236470594479511942902,655096685835909825537257863989165173921883425941535312925291603271122005241117237084693099912013955086047714891380471,314022468416377922509392480482053426649174589606288036438257098179773801351255268590237694069750133603010274564093688,4679299420362381972512490756542286673920968020056009835574881705340352674592364797016034765375509690516092665,4679299420362381972512490756542286673920968020056009835574881705340352674592364767305473822526383092937111290,4679299420362381972512490756542286673920968020056009835574881705340352674592364797016034765465601474541238011,38332820851608633118822324277594412432760570020298832573029430930148169110260651768118249481840753728526854764284,3712298222218347475552893202234811622775601251781615087730511082247966367703733954912089030584208679689887150545679005437,646477496980448533209571823967258758402022232976094033228599816215958600883644723757817250039420894975844018708133630,38332820851608633118822324277594412432760570020298832573029430930148169110260652336045531470525871453702155515647,38332820851608633118822324277594412432760570020298832573029430930148169110260652336055434990840154495901348509440,360143211697052047755211283885091906603090095762331695464641757407006152549001291321703283456694841195460445730208058075129165569,655096685835909825537257863989165173921883425941508349687213431838353217969345672198238311023091361562457342719670018,1414231471745962960962729233873620468899973408466014134552845203051740566066569759742705486147681065417534839602057368690096590665475,11585384216542928576206677883892698881228582158078521069639017605560650770855492976146532614493815473564206792678873044083471615743080196,939058338617233958016142397492273110934536036364122471871929600675958226175355865481405405025434677514925793870140066834663573945682726156875525,2572472061266967941196943200108981671110038238054711594502202148288706980668947849836365479806579745260336468357179094790,172635677703364619258145658431838436145016285152413264954671472114875804459430673786630248424952327646929272298315373695077562120,12357672544497063102299467463329950704481236989682754978260108810842353539502066484829888478977885747150395345750702845303942025968727817,79967857157703836125153547850239889394761160393250530967677417881530253397486676289677797259252135038024218162954,2950293190222250375210690966031558201060837527751727813888228748640849300245546175107130007919782744952531887146463284390883089299211,636626995431349913406502063942222854950752298158477671561612644752255653751821534690940216496146100655366345641277196,38332820851608633118822324277594412432760570020298832573029430930148169110260652660564085128952598236858176091917,646477496980448533209571823967258758402022232976094033228599742656172639454783993748343685673794390912256322931111694,4679299420362381972512490756542286673920968020056009835574881705340352674592364787112514451182559275348244240,4679299420362381972512490756542286673920968020056009835574881705340352674592364767305473822526398486368335633,38332820851608633118822324277594412432760570020298832573029430930148169110260652417185073405446782148494825207570,200602162134785855818984475857304608685577465378579,13384332785133072446585861031623618369855776781525475963562763694195169585745383764491472846206745,13384332785133072565128913700955833961371798319916827121841426772014844208589873360392580928648992,271466519819652939697405646398235251269042057447597707663494276465977200379626430711246843494822771291878002930298192615666988843,60277676143728018342528162419930481511760977925890628953309124511124589686977262464309716511425350935277417379634,4045166370565488035938226900180642631234468612737722354210538762451175366981808417912383325044217915405551343302518880061,2240489748527321771158617522071373463312669713944549792572112529952710467309955893962911257782700503503085773302426521303983522428736,493794722969419926261990702469998551875373757085932584171632507272874207414323417396407843646727533028857105296242668,1633829685685189522115211634542598126517451692938919998092435570016564617863495902654595610615,13312358440098595378705221803995828107674848210831758251292835477502185447782699439920725215552763406020596563639821317187168120884950114247859353599]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 224233770538711728882277423752669625961662246090545558665683164419708782640608238249205609889219683660018699662605950688613530023635245837084037373653372620000784210598617060597837853681392624587740146028300360348884900814137552846128606314151355405819954901646721734852186277739774997355099091591758317461657164202051940339315488374113983134654212806516462717832622749277006680801053212512309598450346370042572027994039900481157200575661822499952263038132040022777003697872203961532640003869346978388943186374267344720425128087473198058368745827953023843699861357683977447026617537745826071574144331606391651150352458628005756086853816614682843387750142993781340899589188037817232598344711948295724238078864763532560481795965623178975743463120117002243916014242588535886783943575267255336182021418962109315315660549647485497008086537299496019472846583755341523325146706876164353391433803570177188485413106708972326818490206668229641641661929225930952310954178358131034736697186376199337937564865932696074501104913903881259717353264451823927881161888774798022205014026292527193282028157968818606772584967944397361500378913475730364912002402976614878449713509580601636295757597597990049426589269912529036080324880847536340619533490822989818679470372750897387359573701982851730037137267780759278258546116768714558186212482512120448395409652626835987016407043034536994513754925487821708523944819151107124708814044221882993055735415782983917030090033213758803408421852603048487736374883211719832176158836797257957606017177780300209451488662419249382969530766194837363748972329505809590475141682343906903349689715218757505749948599104887231010297766611699504731184098213242963626954220158461743223243440432226688253315988531895038325219481975652172262684730711573491987906639200978783215170823102704503191161029119797454273375075749605413330384536473141892950731326497022840614911608437765493592517682304819699930071724975903469948502360407111551304865014606793269825226076234235377030485566698976526152577149182994913778705069567002506354217666271845037971054407561566367334496676857827452489221145270377102779893191325750461126573043538797915800683210768135515790571725813827840166380288488525232244068963025758208582922847471131587599825666037085688331056623718258674128085240040021960810889364084207935144410821587517187677952586072171647833909603474640546945762476900308777078201738321308377415711071513744882448615397794796606616295354379923683477586899367585062469193205436192673531358903113954454717050227800614854837404656508383210289670269966775171307666501854815343459855400892758853487435452405230411497509662590220033823403950364695820915403161525911683600578971557239686883224532453737284660643041522870956077964027177758931866474552876807631769512560809436856683273437930159660545548248121147667098590633229746512996130003477113595964980317457255411931711459626825089239639238483518591857786786258170989489590751468714410498758086967118548533653793688688352046555230275223679778902777900896515673796397739514437507433885523761693392871850927426364067704174021400)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [5497681926989374117619681834889163336592391194988854135573201408117970196325706025780461689478453891193739525966404892737,5497681926989374117619682402293314318302037960156832984904563185746374098062386486721040584580036085741617167835678750916,109644454175810130150290465329377344018654981306468793576036642434897572044457596048411034186279926224,245259765973462607062687603306033232337,22149352037469993207145076353448405,12177148881685684902294836355936064282274085335,184820591878377475335580194189432824615594488404781600960353949796456300255968042790787893747918909821052454113173306540791282151,832357948713855320679946610994902333676329336751175731561817461662230732030017721240554958217644106313430909174669530839154581567789548722829822,1862167346813981884019320178071315233487359]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4200055302328739843431292206896920137170033544922299246860356326806614543296451014376895352422979123028768497949577119742483006510281226430671963730405741927562298508007029940480345103447846689459182096034370038932009543639072809870410020122955040801907780738057106176226587167582738362721642600224899104374651921003203717544668806888058536747549791881640824051441638895736635190525390619043363492755466535838160715462028346652223566739837526739139499919831701194625171442941425526309928276775373990860713963942418687200504964787348290433264226629152552303756075973973827889241025198388086647913411297531130216629392715506288954419016559455540517228139888691487489016666809015902658203611077922008883758022544836671166232925056064136486350051178588085152366756612414107151294296368758768884332972965280523499431751842619279294313628771797003307418854013576053102534929416920742777965077673033617550190168730305770463915192211983938510937851729022845349982004432694564841856519852615301826533284575811121093693453532080752368824875180454013380160693238627138967978191259302158135475802225444236730994027399545105226284806880611464520360683405156532928147923852365900877398334136343865615543661976135316300419293707501438336722991100818024408839281096778299940994204302059181631718163994448960686818321598269059803862646638547237008425962654181085384830892298604239684816079094892053521826073826811213874228246461737023558321667543441247986339006107349337495497047454338434107659379340246829549952725659659546675973602654003690340831010808530825136982761497675906381669547127564911738749339670981225147814417954629919547070333588336436802083888578388477238654639856850348431382994712262998715772483656940113902583768261092241997875140484962503018917692638849586623274295045480650361321227989734174466843030344928128406321878204033432156762269141242651578233411480837020751759502131688339691418430672277925347964573570117801361833278801412272419317312164755520556654291084901214027903517067805499985380495966576242841309658461800899091257152757534068447242966798170979875137699225926002069080164417288892167812964353029521639471042011188243217542916985315397371106606913646642364832924335580033303559226500939891801273629555934435991030106670116176576566742664949833906992459297218416663774111864358290561260931586763813031572650399658156352702325210597367503392154913019872763202417621621135119512245604510951421971863713725054547885241138305529715049793190013617312413648549659621083279928274396732190393967391928157554345815717908175908815058451451900823831062843875106440150713671015007788907580754734298940779393920743048993556599346287445779063358728116734081823235082283111816312279019410326051583906504104579907077063017290376946367189848578633326362690693851266554402700852301174703515433964047008774510273654749263957108)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [314022468416377922509392480482053426649174589606288036438257098179773801351255268590237664353143380974098029675133792,287035709996600874699921110937308112370042528671921577668018673398726796635033602626608553599309713648294967117767880200333409156,571203542524704830630969563755025962520228796663801392428918679047859818114056943846704984783034517666693,2572472061266967941196943200108981671899269710316645568628564017645915690630842226966009264115439305530790663391702793094,314022468416377922510560614695573435472809511206221734560756098196654536689971027629961982911923013504362586763803527,2572472061266967941206512655726830655905719204838379669337976055386512474119610255984437974198598742211645193319006452616,314022468416377922509392480482053426745516322060137398514229006060292442703960232783693239305949176051809866139941769,2572472061266967941196943200108981671899269710316645568628564017645915690630842226966009264115439305530790667790823046026,2572472061266967941196943200108981671899269710316645568628564017645915690630976053231222829052573274162582633524641250187,2572472061266967941197763552687005535695765506893339743231299658985192487651123916156676707764624503717645551834719435660,38332820851612460907922866516983757180789130781143894474869173954638909083536402145441308683866738839001101351821,1674865130926675539804620331237806129956643922224833435579398099366148935024505543410346926582060733875671533075947831428725830957966,4679299420362381972529400110964043675541602341919438650338158684331366074666185208865319635608287742561205135,314022468416377922509392480482053426745516322060137398514229006060292442659358742386875431465394537649838124896992144,38332820851608633118960844714128072662691905367570745533188866011356453735225241933022400010922763422811948170129,2572472061266967941196943200108981671717144501670483468229864463881210793133116585804871183998081892117768397648830774162,4679299420362381972526416050099128275104575671140763656830516754497196498482621559519424904077293399402724243,38332820851608633118936401774624668371311576830405488669212671738991201561613882008273574125264644216808932490132,2572472061266967941206240083764318820068889632794047857263371121351173301424187521398916659024955253093408267187586710421,35038538817944442804139386087324263222429229192248434527365843226253560305967671372219681325551050365147447770015529133259670,1414231471745962960962729233873620469333857998347953474775424771485641574301788284640616843905132617432478444177820433853798282279831,2572472061266967941196943200108981671899269710316645568628564017645915690630842226966009264115439305530790663391434357656,4679299420362381972512490756542286675356571705045363284859493465129918493710942196532809645970710537869310873,314022468416377922509459246380176716211574577918108696181032462159504866505058760007156345184153730669315669971024794,38332820851608633118936401774624668366788227340410020818109713354233154317673076091780585816130418494654807915419,38332820851608633118936410229301842197247131599770267810301484706486169491919687002787970026460924983793357536156,4679299420362381972526416050099123751754937391029126902577199538006080890073599382368072990469100630792321949,38332820851608633118964918786080704579585199238867133637534027960241741595181995435826752273336599003956062043038,314022468416377922509392480482053426649174589606288036438257098179773801351255267260604050092761227200632485232884639,2572472061266967941206512655726830655905719207552477616720671683667655347448325961109931675286658914256197519279632006048,127620573773418313024060653306746518433,172635677703364619258787923160358059728165579400898430911845327621195601958313255759417250772115966299057066367825973721929202595,11061866599845210652677771306939135983858662309,233962301564951798161055355702576987049,571203542524704830628966156804478353750118166510743388131699426921429769847700767586824311604804673715115,7185451149238194358158376507775777662397683938889580806195424449084335,4679299420362381972512490756542286673920968020056009835574881705340352674592364856437156651163854669699201969,233962301564951795799818084281129909170,233962301564951795799764016896077216691,249914984625692740376691234898991299508,14185327923603413720071488006174719878850493682287719614277270749553512100429384896472136312175546,1731607412549244839780539746940309428382570327622781361033529397717618632015811236458138450876,29856974733472188943132180963965886,271179956122050645967460099148338707391,4679299420362381972525918726862713965112782008780980081737099081855283542356159116467631778838749745479007225,4679299420362381972525918726862713965112957253371432883671826207314242229589938239722824405423302319758490619,254543487018622576466132034909927289217479344089458840973890031605208450158904545612563377853782544820700727613662052125868407807]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3597046828476229013071070646305606797698081681080514510599191714170241474416742875561498364458570093370990842258767420457773785114569995832328006420316591793668668512094708909917329733852228949620235450675044420525523624283121692816575618359501404389700714319889174374630560218988091573406656242977760992848749348503588715094040547069665004154841896056204922593537912778336909841776588912922142696942429844713633505901799036253000232963061930999842588090403256426736982931807725665982983749922799403199062530935935179430115392387733578914043822004515865664808101250164037981177210810572792065672152044748823397890092471290517926056075153446745146943152885874079770309622780296482364406465363550699472788320705601390413010772698708917727173700357361988906697272321194899606675151291435273147465556399799434825199912453955565709138426481668077428739337461424626178422688265953242090382860997919919920475157978364136806815023525103044128415631436983768309929505537999243815105928904301012127971375164389318375802438468481101497955971340318298698457124483101151294465821403892045733372612106004804216896080154945775560747326979517944278741995362410403545760611381142045160900001526921413081489669605151608064335930519637813906618034181217566677971184626428808769481425414754127463696599539709645001454599083273283396398678247683987009189895545231956319324485400534881287129718354698220225487481146712749409223375192963327752640276092783336827293936516211100036961473503549215011095391964597695854959167260236549130631727242621295092604590662472526068481332656258605549191297413271616291599627680538864513788662971545096666508394302471495925616424029700640851151843556757405048741744714914376207704197092316786656659422677455830106084433019394842590402568133057616752570596713936721135802979147002863034841949699869812466726720043051838331892687958543567775133510617767176366461832285468435426721989773254712008140372926731683320201373015932823942853512868905765991666124000298205284498951335864360162281837936951948718166981659887577366108834181749638434397594886429854508411954220493808455893489698112795492836694559919707946361795060655302576867872831198455322726149626385675059203182086114844819002070189488120986866007069751973599025840507009748118209358894606547320749913444388484124129198865099467062541680274558060245607799630549856073764774589376653348322655289922172253820883668400532658590863036524360878021695061373615126228660850749139760230102548558925013449783660639508588378955619251040582783253900216042025001496809151700763968264621033067800900012525002798384828730281969884050719414946416731223961044300062639982538639088443640903852986388228366858084786228601633131622507132878744586696203108068354657356481231251487525268964891320837472252028698353461915743366582190651156286508967900380942173784340327880630888328935294366255698537543168902498511055325112323573743008887349224274534174430409945949956190742609728084821136716843509912193829495482065061009704673)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [69726994937097757645337562663297563271414965522005857255117581514347844456973059749471827527376944473,38332820851608633118899733634838001024823615084919238779013492184259827847974797095615519835950414991329304100315,2572472061266967941196943200108981671899269710316645568628564017645915690630842226966009264115435678753457933487884582366,522114914923078459562948138826457959472917208012737321353884772460697925361609930606500548818475641642761891226959331,571203542524704830629391145280092557650106733864507283317271723491129954590740931174805237198347009375727,571203542524704830628966156809906329085586203086164797817969037124143643500097361701388713883375761473008,571203542524704830628966156804478353938852603927139902362536053446350710385324893968447649448771790683633,571203542524704830628966156804478353938852603927139902362536053446350710385324893968447649448771790683634,4679299420362381972530394635990402044892369173578087846552627646178961868862401532986447062415518450948619764,1414231471746053746886610166319284970342121282096244721775026027061942823226778377232657377786940115853921003518142154740097026735606,61480129946108220955207576485972318948273585135661925479086133015494985989059456974500601436522312984347359165946,124955209249291213924462252742774567389124139016119263976931819709208683927197087277175529396189281788,4679299420362381972534375771960688192620831117973195471777402146754050308234803867565921012257928739993796093,2572472061266967941207880221459173584350202505699238239248917823543281858695493950400228827737045854508696120234843684351]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 352669321237143366450719721477036489395015586717264494994727934204000453664470318544235580900276353655076292976500574283107349459933330050953674939289927480678434643706813476809562499999434626001167097993810850815136735052628796379046251342299992649614223421853915409772297996486292952033420703928892205920696978368993020636177937523623411247804617363939415867932135328580493841094763273407249433478194846005392015846440936687246924578555252799653352113436871389903915657093284063086219053912368561597606326883306441779873547865421770556053059209830861858173274049675415884634410647876700142129720401361699480090668253712407916298808774805523333273286704410517361955679083659045558462893648472008242279447196146723661584351789221689361685562301424891101493396351049407164266365447284020867645393739857848937920346243537445437888800143622556921997527227539131394346252419972973233690152692285812555125381882614317356668904317581887597083162645276878309677837200272001879562413787619085356889240575267391910151085538882900012383418310632659234494717157986239700320694833512618557402557012551153430588489410604692175744660896066257656390036605196320967776952184746166341365757857522389964015973515505589652646688225131099350150145420406061113104821801747213262141168075936028178160916487329247130862518403004211343155788412947245201832059270373290558869874484016696192560129119998637280709571410662507742840031661149559227100518135360372306211174636522636887220466987986613519526816956049338940074313435103685981698316189428297859827190899362404864832930237628563145780374537356350580161801565685030706112872251272747837825512492433188303972251456345023418258451548060115429309161823967446529646591708316671827949658839092138866026807061771964259395251568535980520257989173559980598310162268800919698777819772084784860888019270534189037093091246610865450748573408579854504454166141211980407059748101541150439738252370927242157839179941547599616193769476652701488909064403196598232310336665994128723476248207523437507635248678516276383806321323916823980199457837052920698982409099602331110776560352072124019081092610904234958951578513261258949028428869441454628312504307778243197670996573892425492962424252901237759268296876074577482502349284494659130462342756224951348955515221022476036840922376468463373277407198758834500516232882576368507200322640334433942848005664537616830027413270646342288577782221728911282288209628885036528440042993538623149470838103327825088152260369012856783596607703119697985357909275595307257589959717438886578139154501405084085065975518036425490320917947421115918734578275248232301461757064075166155856155112752801288993282695780361538493939429168691578861346017427226155875583076017609045377216286971109530304500197746804764674102682996812332718799128773368964255510268)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [314022468416377922509392480482053426745516322060137398514229006060292442703960232783936677748466712100926594383724036,69726994937097757645137470313046674051636101517153086374205362924261266634410887832190489048754798085,3107083407041728274852287379936491019036682187985865290487443228932443875744142560156184738582695374592743647707775745554,25453227270485838027589938216439734427948500483980208459673134931414580230096015852799468702350775888419473454085233363238422,3307929332865723845060753669655,114631144850736567140642382506380994987125981001479793929678906332514431906171370298023120730643881489024248711591018356898901131198434754073,314022468416377922510560626919779132800991113871818590108273641980559216465701405730806887018023689139263171331210778,4679299420362381972512490756542286673920968020056009835574881705340352674592364856437156651073762885674057243,28640030162089972713864376595430941,249914984625692740376673150131199852064,63734730825571100853981462939193005025962446904458505814440731822836194626900251470741492927566549980317994827297,571203542524704830631637652618097053224661606599355616658674912560725210724642496967955053164947723894307,571203542524704830631151688963672124620627496217566097326416404689020956194174301260118007059772505964069,38332820851608633118822324277837260885579851385959513097424324722795704308256416935644279068851580649044239826470,571203542524729278545223486866090133065862166204889910757204840216439864704630862951851241453125447564840,571203542524729277550577014046516848755097669911248230556292538621744429823702909165532247428058696498729,33716426880363945514488888589625783825342875310439943393136105310623185210982478858379724709502916357807249034219444878032426,571203542524704830631394700435469458079012560124314027898926969957379395668548444012171666026252321537581,571203542524704830628966156809001703388398278147497641448915918037038178869679842486790143212315815820847,571203542524704830631151688963672124620650533884043926581131304465205306257597562751818219810350728068656,522114914923078458195816185140080472125184198500671086556979842494529000793487377667718116681723261748267328901070385,68544546035091911471585348990792021230127112491524121277981727900748234500921453784733557225389948284839384956467,38332820851608633118863070966214255377819707656911281583587486418292911228819447237581108952250927202479363964469,522114914923078459562948138818002857369922014003594463494548650413047950259223473757340825412614840396039115426086454,3773395998924552176818978307639,63734730825571101020867692726624812341537167931993902164940816117039973197052127584567686436802426991407702064696,571203542524704830631637652618097053224661606599355616658674912560725210724642496967955053164947723894329,314022468416389122055024563012940177265668878370213461928603400361792997736150039524837610121230455240429861641240122,523346227616715787038331858833067495861481374901592693612701500902612670710034495419870737492484666296573581705985595,561516921119472938775227178932570362740957617247402652833874011375558756939155960215880029958582355602761891224600124,38332820851610000250857505523866018571332643270029587485368426656886190267167669155558496932262962111934351130173,37682762693105437108200381258842488107492406326339407386512242512565868281718746051311461744628854589821749652929445464489535,38332820851608633118985297103258769360085017908616428016994574969152653281552366007961677625318713401632379485764,571203542524704830630180354517559260085190802930632167127810101045679236496971656546948767667748123819592,63734730825571101020867692727353290940421186128739110106198530152586902921779784121555560352701393675303251983945,571203542524704830628966156809906329085586203086164797817969037124143643500097361701388713883375761473100,68694852760389436798170275747043869907653427103734791842883475616283889039476649041564520969670616719220040384078,522114914923078459562948138816510280547008393711127922900579754675469218434536210505475593709401286832853288996683343,6972806996152342100127524912863624392579207673805439123445587343459736673264314763848022440351703915447828197,571203542524704830629512562085856665717062237900161582503651773694755063536541346031101019319708833398502,69726994937081342942915803252479129778692234573678229107213313957875542455128578379295700220615507687,506870847431563412105403840719247188564057828881295150759956528878,4679299420362381972512490756542286673920968020056009835574881705340352674592364787112514451092467491323100911,1916619174420104952086645866542351421849339,314022468416389122055024681164010744084320601792995683161417666387562567265236661396398460742117519035309926853492477,314022468416377922510060037554789741127309708664345313989397995898091936847502825894237624455166857367699913355411198,9991713947239185524434291869785103437359005439,360143211697052047755211283885091906603090095762331695464641716963793937357740431471418296641808907988847786288555905964277088033,94907467501919670896476761510343357430641386885305543755405596364532116469804345844167763577888743183542082576075565026454303354555799289665,172635677703378164901220386018197703371086569185597364427084785261245547928364670136824288836936076537585591705002381892783292281,16994518166792686653381980416440743149986037628,55317554208909682565225563982491073006557629377017063932204732252397727890782700291122887161723044504174480965575,314022468416377922509692869962230262194980832634096374797850051386443918694578256379139471681236303617120440038834136,2046402869938864730988128180544928320426451624799819170647190083948573502520735020693723006634864864717118573643427839710845219225599]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 8393339757799237671141428803850328593998341032075890118960021176680401198914871116877124295334858136777798104470316920393896167372007758500219544975311556360425101150134009509769893683786647242603279343849120144993685098738308265278878754161359843729120364826914995484411552057066202789674174757648057254749251816679471524078366025187893705387412244040225296451336111061083988311971391955493989613223613813450087104829952920764025096493197617017776893574380962709149091870927202908806628146016720158243389305385777932480062152994055333866776064984214443191022947409736297273624917537772395393726462028846312653722614424366369817896445115533676297811666680430839159783045275044502198317345603020229646850137133602926738860076348453035396757820684375791485952281149056104475346049356951034862962467245694660579648725370004788345110667703843940259696801215384146571206692549047487711942340516313390242166978364723422778869446788004092934394107894647881728946030386865476234328178302869975423443467448513114414227479110759122384141938220479894167983771335873041957824083413186181933225246607769627991246164676987711406441902290825139828602066796853922327430358973535846135032715880253719325141224441744029978168129656323776734619807316762849671954550328330074229385130565246872189102356965221305649885029005627839312748281465307556137339112668163544458356204751467590076972898502914300298032664552586220207209868780973033205241421132169230200235359233049350775019203977843095145630855392651750485569382346076316308321525206905628018199495738915605304852559994187791097344233758905738120213830804087628108177372979542141780925378710021648076298715030276586963698253034873972028274189349601554695149370918271588005753013334522444229783875688514253593298965631824272795413709858711331366618016493701925703021711582508473699123479652252400228761268060302761065833446967833573715847551159033817758503822819307839483826010810745285581099130024600655079969578202047593584381726795992971796388036834977104792016400866309350250683565458247235499087659035025858550225159006949589379642573258243366898572422786668942991168925069524408717252396126664885742179941348108626351810677433679992449360266452901289790692642123522592973760691883570580296746516920827559932036791055948909411369108992184408441439082254621127502737008471862285175904987808717065524993177241881680340666731421220358738388998847576572315293783647046911151777927535707530623471278548568823573438971295371398514608574505681955641088384580112834111561083589083796806733658272332295646665794549515720493834360352259120857666227844624473645411626818897431183480541478275051233058259126780461158441396746068813061985476698960013500580265119010667185473244848506821739988366367162922601427809355633467287671675905262329860492775027233699308686926097214861654336839970541724241122171919134610245373558061257284428917275531849105893579725483699711463938760592696650604351047677547120155937336319977361864082152030291376054182209645860290633558307909167346918817094189348069855449079521240807713573572731385980993301045967429087185574125727243528044554)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69726994937097757645204170176496175014287011747275848785270614492013026527199604612694711602031739275,172635677703364619258145658431838436145016285152413264954671472114875804459481558890341465939153441192185407654906629096453816716,35121170814043223787261708619195430433122140599683386057898737638093941723233215132003254326249108755633579413119444248019344,1916619174420085140209133430378706309267858,4679299420362381972521940687376717050287505871829528455381412670095901901560098523068857202215060005638488467,38332820851610000250857490602165548982625595504176447989331469770726684293963627871684278577923508881827182002581,5394879948351172900139279711907312963107270972690307946418940649664964034329964028769392347141050794768449942,2308629783217860725039893549370041953436058,245252869924484385075788577840875225500,2572472061267206471786184885184518526696990899353774401538842153622367356852630692777810816740022669296271889255398228381,314022468416377922509392480482053426649174589606288036438257098179773801351255267259954983268837473634293122651505056,118354694230066082817700784554846846373139076608624278710819552025657959704568862391862399289682500311307631697530117005127945869387658019235,4679299420362548858747254092009423195192984183714171260148187552246311976720970688965656528858455555394617771,571203542524704830628966156804478353750118166510743388131699426921429769847700767586824311589410974056879,314022468416389122055024681160529481429452095297908007424389920506859374209655222057078641885901284232915401731850710,571203542524704830628966156804478353750118166510743388131699426921431764014282347440514871641056011731442,9991888171811049124175093249173668125490070006,2572472061267078035863688807001671071579636301241609050512247719987897101775820665246652628551201045177687256728449696255]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1218546937644128973707597688126861676932714375124789712246598243061639566959193739056308501579975612671213164441593587908101343882629785108849327326385493110083887814113811944252287486529717735234397749562954466228688281937849860418962196380290707079714376277714012948061329673538492567711861349879772032303330027655825348101886881630723917287073076343284478837159129130454739159795239444222984415813860194427671997485154256767714388727288476761409995868096257112307098865299696956958990551233934308093921217709999039338945018115020910119508777953837925317094660626346944952620671838944428751215210360814582735333570110869705531784938833404782791751460951524270146752297512061647876153128163999900737986020122708221477819168470288158461235666244728703176997240178426991476051922737050270014000425744745243499199698789630358701520454577121844196078558664278772301160624366172854933298013648932672972924700524887029530743347568077689828070390282046014292423316010801114188577396126255202396894876044906838805954567098229434187408534617480315120967634425108199958253741520007582379955889912173285581418316513032770678126150204704383501013012572540767602608372845438667461292207172089825353811058949851294485104459603720216472585629043615604262728181270793844358600596117029702369645845394085883442470451421522915105492635177818209951742639863684218748033308674190941089911834290117590879033898782803872549654322191591140392231443647258482336871470120017916451442826166603762830781399283474765847180849837288508742916769937178539968178536857007257088844364414763049900314265539269124075556867830414906012595111046691273212990776591379725373640642358877542066805809073246528758858833293639165505917046582707472838079112327348289010558825635654506451914384977124772543200745864574690306365738982782882100182282647500538353988771850046518660710226158477658926465822234486102248435903522032735088884097524070564136804687678582052165080801783308568438264045893933576322796157127819984117561018752026163213172557792223081650609562940851790633758548269851271622585782734198300189149958727607802876472666080350925585510250508606114104654297782290117743823728240194631023905986888825727949878658640777055647599176381244948650372778439841710670863302411887648897044900904351156983316462186657942222727135323178877109624673854013330338918779273696750517993181174590082531601371813390785972282129820822606516714632686827628039568790957443806629630861739991654571596886430265910419907611451261432141668504361929762695016979318288646867449824808443544011667176105746477299035505736728360475641346571643273003281056646622191691070526369044708064638839647258309139206241979449805972845092706138143721322774402230789602232034268033213421594367446925559136004418111490760665326889468601963324581724445154945789296970108533183541285351882655731950925105271720321262059978592)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [8511596061657441118791195106573080327363582946520200194890788598677959588877896832436187999355659]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 268 s25 16896 (Replay.Compact.unpack 268 16896 3482449300162481746171390140881890235810170589636305255641244960436316923243514774270336001486387137192441259131891726785446608439439544664479478213523807493344518304285656117605625219301232033854070731768596161014063320582780932393492064867459693453012543436448969429058824214477985172430874084623028796296992902650519037406488172014821302939516235597874109500644058129879167384742829019129712526784982474938315946169729937891646712511536938185642784731235736028930727937667144276004551298129722921131420566925117807093379850810214339551368673406458763483088509657177622537764797657759038547858498303025242561620116816358279933461373485065036000204436352472675372861627173603510424696629305017802840902489896792663940912476143833325542067283934012991234329278472559942839631780346135575929277396536549633877441951979965633939033340824451502103116425270376244387027337078629924901421539122604853603389145085140691218996566223864750157416928576618850242650752667989099950767602995849468086079001911688126065853802357715043346055255913639844420303608456978393897163731137355261705682257693927254943984549090333038831296735593774812692539221176412068582804443337246720717956131447804642995463667637467312160243028009561461879337887741275078107652067224489202479903513362557223052899293347264147484791166068615592256463959331789227553058927415670480520713829404017643225523691457768828932116087572571074749351353183027087822036047493504247023417464383000006738363433611693904)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180819026115209283808997568534716321969957773190103048 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17163
  rw [show get s26 17163 = 61966860498547015211501180819026115209283808997568534716321969957773190103048 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180819026115209283808997568534716321969957773190103048)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180819026115209283808997568534716321969957773190103048 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180819026115209283808997568534716321969957773190103048 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b56,b60,b61,b62,b64,b65,b76,b77,b84,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact eq.mpr (j11.mpr trivial)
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
  have b64 : total t p u 64 = false := by
    have eq : total t p u 64 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b56 b60 b61 b62 b64 b65 b76 b77 b84 b86 b112 b113 b124 b125 b127
