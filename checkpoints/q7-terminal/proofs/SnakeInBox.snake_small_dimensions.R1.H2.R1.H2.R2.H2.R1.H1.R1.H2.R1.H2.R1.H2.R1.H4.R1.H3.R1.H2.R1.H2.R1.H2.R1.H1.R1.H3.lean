import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934023614467)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)))) (.fork (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4227341)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501))) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339998553290462583100424198))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 48930482233353)))) (.fork (.fork (leaf 84114854322185) (leaf 84118612484121)) (.fork (leaf 84118612418569) (.fork (leaf 693273020434023940974270644232) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4358439) (.fork (leaf 31338833174537) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374829) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4374835))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 65425170161703)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 66524279136309))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279021593) (leaf 34638710399003)) (.fork (leaf 67624059232283) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797))) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042021381) (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237))) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 4211015) (leaf 4260167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260175) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62128917192721) (leaf 831958574674831012416107118608)))) (.fork (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 51132995625029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4227413) (.fork (leaf 4325717) (leaf 4342101))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427317907539) (leaf 118205486653523)) (.fork (leaf 65427317907479) (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526963769429))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 67626206978075)))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4292959)) (.fork (leaf 53332690051153) (.fork (leaf 53332690018337) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4358501))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 66528037642343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68726792478765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 61030076637231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425135972398) (leaf 906244044492249402425136169006)))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4358511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856946257) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4276599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358519) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505991) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 119310501748873) (leaf 85221748859011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 119307280507029)))) (.fork (.fork (leaf 101715094347801) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (leaf 103914386186389)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))) (.fork (leaf 4522399) (.fork (leaf 124805644050563) (leaf 124806046703747))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 97318390292525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555183) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 100617462112307))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 102816619585587)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4473269) (leaf 101717107859607)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 100616522358839)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703129) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 103915996946589) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 105015911309487) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 105015642808479) (leaf 140200551833775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128106595147913) (leaf 128107668906181)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178546321) (leaf 134704738771029)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 119311441764553) (leaf 119311441764505))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 121510733373595)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 121510330736797))) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4440541) (leaf 140202699579599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134705544192197))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 140203773255855)))) (.fork (.fork (leaf 141304358904047) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 134706483716307) (leaf 134706483601589))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857083))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304359002363)))) (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304358904001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 137998977949721)))) (.fork (.fork (leaf 98418035154991) (.fork (leaf 138000454344751) (leaf 99517815234611))) (.fork (leaf 138000722780211) (.fork (leaf 117110135758901) (leaf 138000856997941))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) :=
  ⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196))))) :=
  ⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13423370312))))) :=
  ⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 113263388508236))))) :=
  ⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2744331) (leaf 2891787))) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3121163))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 11 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (leaf 22885302288) (.fork (leaf 23690608656) (leaf 23959044112))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 49 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24093261840) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))) :=
  ⟨⟨⟨(endpointC h 7 0 50 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072583696) (leaf 33354285072)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596435))))) :=
  ⟨⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744355) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))))) :=
  ⟨⟨⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 24764596270))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301467182) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20201340992) (.fork (leaf 20738211904) (leaf 21543518272))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 21 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 23959437376) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224))))) :=
  ⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 49 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 62 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344)))) (.fork (.fork (leaf 19932971080) (.fork (leaf 21543583816) (leaf 24764809288))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33354743880)))) (.fork (.fork (leaf 19933003852) (leaf 20201439308)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 21 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 27449213006) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 25301778516))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 27449278550) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 11 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22886088816) (leaf 23691395184))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31073370224) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 46574649350) (leaf 7586487)))) (.fork (.fork (leaf 7881631) (leaf 46843117578)) (.fork (leaf 67116753595) (.fork (leaf 46977351692) (leaf 69667201725))))) :=
  ⟨⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(missingC h 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47111585806) (leaf 72217649855)) (.fork (leaf 47245819920) (.fork (leaf 74768097985) (leaf 47380054034)))) (.fork (.fork (leaf 77318546115) (.fork (leaf 9733249) (leaf 10028197))) (.fork (leaf 10323145) (.fork (leaf 10618093) (leaf 10913041))))) :=
  ⟨⟨⟨(missingC h 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide))⟩,⟨(missingC h 7 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 5 (by decide)),(missingC h 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 6 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11207989) (leaf 11502937)) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060)))) (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106715816667))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575)))) (.fork (.fork (leaf 14796523) (.fork (leaf 15091471) (leaf 50064736314))) (.fork (leaf 126179762923) (.fork (leaf 15697753) (leaf 50333204542))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide)),(missingC h 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131146425071) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 16910317)))) (.fork (.fork (leaf 17205265) (leaf 17500213)) (.fork (leaf 17795161) (.fork (leaf 18090109) (leaf 18385057))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18680005) (leaf 18974953)) (.fork (leaf 19269901) (.fork (leaf 19564849) (leaf 19859797)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 165241889547) (leaf 20466079))) (.fork (leaf 52480950366) (.fork (leaf 170208551695) (leaf 21072361))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 44 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide))⟩⟩,⟨(missingC h 46 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21367309) (leaf 21662257)) (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 22268539)))) (.fork (.fork (leaf 53286355050) (leaf 184974304027)) (.fork (leaf 53420589164) (.fork (leaf 187524752157) (leaf 23186155))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩,⟨(missingC h 50 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩,⟨(missingC h 53 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),(missingC h 56 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)))) (.fork (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4227341)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501))) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 48930482233353)))) (.fork (.fork (leaf 84114854322185) (leaf 84118612484121)) (.fork (leaf 84118612418569) (.fork (leaf 693273020434023940974270644232) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045)))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4358439) (.fork (leaf 31338833174537) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4374829) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4374835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 65425170161703)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 66524279136309))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 34638710399003)) (.fork (leaf 67624059232283) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797))) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042021381) (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237))) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 4211015) (leaf 4260167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62128917192721) (leaf 831958574674831012416107118608)))) (.fork (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 51132995625029)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4227413) (.fork (leaf 4325717) (leaf 4342101))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 118205486653523)) (.fork (leaf 65427317907479) (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526963769429)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 67626206978075)))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4292959)) (.fork (leaf 53332690051153) (.fork (leaf 53332690018337) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4358501))))) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 61030076637231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425135972398) (leaf 906244044492249402425136169006)))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4358511))))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4358519) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4505991) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 119310501748873) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 119307280507029)))) (.fork (.fork (leaf 101715094347801) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 103914386186389)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))) (.fork (leaf 4522399) (.fork (leaf 124805644050563) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4555183) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 100617462112307))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 102816619585587)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4473269) (leaf 101717107859607)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 100616522358839)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703129) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 103915996946589) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 105015911309487) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 105015642808479) (leaf 140200551833775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128106595147913) (leaf 128107668906181)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 134704738771029)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 121510733373595)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 121510330736797))) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4440541) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 140203773255855)))) (.fork (.fork (leaf 141304358904047) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 134706483716307) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304359002363)))) (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 137998977949721)))) (.fork (.fork (leaf 98418035154991) (.fork (leaf 138000454344751) (leaf 99517815234611))) (.fork (leaf 138000722780211) (.fork (leaf 117110135758901) (leaf 138000856997941)))))) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2744331) (leaf 2891787))) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3121163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (leaf 22885302288) (.fork (leaf 23690608656) (leaf 23959044112)))))) (.fork (.fork (.fork (.fork (leaf 24093261840) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 31072583696) (leaf 33354285072)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2744355) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 24764596270))))) (.fork (.fork (.fork (leaf 25301467182) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20201340992) (.fork (leaf 20738211904) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 23959437376) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344)))) (.fork (.fork (leaf 19932971080) (.fork (leaf 21543583816) (leaf 24764809288))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33354743880)))) (.fork (.fork (leaf 19933003852) (leaf 20201439308)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 27449213006) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 27449278550) (.fork (leaf 30133633110) (leaf 30938939478)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22886088816) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31073370224) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 46574649350) (leaf 7586487)))) (.fork (.fork (leaf 7881631) (leaf 46843117578)) (.fork (leaf 67116753595) (.fork (leaf 46977351692) (leaf 69667201725))))) (.fork (.fork (.fork (leaf 47111585806) (leaf 72217649855)) (.fork (leaf 47245819920) (.fork (leaf 74768097985) (leaf 47380054034)))) (.fork (.fork (leaf 77318546115) (.fork (leaf 9733249) (leaf 10028197))) (.fork (leaf 10323145) (.fork (leaf 10618093) (leaf 10913041)))))) (.fork (.fork (.fork (.fork (leaf 11207989) (leaf 11502937)) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060)))) (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106715816667))))) (.fork (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575)))) (.fork (.fork (leaf 14796523) (.fork (leaf 15091471) (leaf 50064736314))) (.fork (leaf 126179762923) (.fork (leaf 15697753) (leaf 50333204542))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131146425071) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 16910317)))) (.fork (.fork (leaf 17205265) (leaf 17500213)) (.fork (leaf 17795161) (.fork (leaf 18090109) (leaf 18385057))))) (.fork (.fork (.fork (leaf 18680005) (leaf 18974953)) (.fork (leaf 19269901) (.fork (leaf 19564849) (leaf 19859797)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 165241889547) (leaf 20466079))) (.fork (leaf 52480950366) (.fork (leaf 170208551695) (leaf 21072361)))))) (.fork (.fork (.fork (.fork (leaf 21367309) (leaf 21662257)) (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 22268539)))) (.fork (.fork (leaf 53286355050) (leaf 184974304027)) (.fork (leaf 53420589164) (.fork (leaf 187524752157) (leaf 23186155))))) (.fork (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172600616895098206425096,31584645172782617628682,43893531317140859200334999466348556,29856974738307892275596510602104846,249914984625692740376979467474434691092,289787362923792259055307651535326547998,769630769184,204715715923834479875035254791665913891,252573765135816229811806240186385731620,2795589178279578608743152335584827031729545696354209435689,252573765135816230549585931142220648490,42512821916204311943080085215842347,180786690887057399296261342489443831853,252573765135816230549585931140341338159,65041907921175605201674990179909239969990794612790,30830530399283172329856185555914808,19180040270022906191279623248289334568771031098,180786690887057399296261375476134842428,4536095224758256227553485590589,32886730854116157514563312765433374896712696565825,29856974738307891843248747082846277,2177945403340812686520137377560824216293446,204715716399240931661029344854877540425,43567269502090665129625028923592780,252573765581478272060221599536183152718,196739373710084838569004015051107209299,180786691055417244786286724495748370517,3169205089899514502266808701017,139864739930,140940972127,145237708896,110339657826,3644650234838908657026756776035,3644650234838908665822849798244,252573765135816230549585931148931764325,271179793743935201530920368754601496678,24989711405599679413259709092335720,42269670743487100654289191162679402,29856974738307892383682901658996843,26449559607646075569163022626820206,149531234415,129667010672,139865002097,212692057483959033993285391561339703410,291121621541477460303176515835970392180,140938743925,3347527697054309484932488564854,249914984625687904231177344765005566074,42918648374063510722972253082226812,159516447083345077272912675471578501245,26854801702185222375792807223038080,28337441763843861024898,233962301564917945434128989302559871107,212692057929625910616795628322530791572,329668097554835392535778668967513034901,2206991148294064896001969964121238533673771585601999573146,329669314667782341886561352488838500514,212692057483959033993285395959386706083,3169281252668872079474821173414,249914984625692740377231669061352165547,212692057483949362586728481124206514348,3624840776063483376198047174833,196739374185455023761037313553412001980,265862232723678546680097515606527971546,265862232723678548598829126245079847131,24015571433298488652639064568369508,196735561181581219780415100482062913907,212692057483930019773614647058216292768,265862476172014914599720371987679809958,43162096766047774152942870219264423,751328401830199965595201289394025873053751355124290011,285804709201814690946484862032551547356,34887626399937359663897861271523805,43242750948432238402841872903016927,1889953984792138429940921361559270869696232577311877332889955197007097043826807292,563780948477,1889953984792138431586425918880476911851201759869227837872691062640676907175416319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 319160766217773553476509825489674024108262629027075709867552829372661639534596869437562018759945895966488988412037700202867791641008383830480507421369836447519417865565362143607767997556979222056264291620219181410817980762458576674013220391786735987618038516472712285907268011499009440774454821771918856335040968766523318456890490413088305825417496478887699210261117976883378537286919575784792661925579693876666111266693899857547344247827814232971841960610346745543037667561887505316489378905262960969621408908602443700708450185291607978569005701550625058203848336094847959963772988354192132706524256711570871226325027006399327495972612663330200652337098154482594383255624310430970764541922066402363659442249523814466289878032382549622375695569571839069054826000904948857186344340978777101121210190083314475400671062063404330056736874240083761105560083204596435304316572340544487739438890501236733317845656089793915926495495338121932923944279144174702604948615666751569473488512103180483389891143798855814014067742109534238642064887395076167962368501098538914458111535279662890000567805579063044904290868210569896505003024446306870609261602877194378356202818217898116430418058432847011306582467553044827645533706614327172698049169147722935960146139847519590912873718743782296728178741208464188224969599129202228459692835698836993540711179323097453512149505265732673702426154617374721001818354232127365421443814496232674253829757321330212195416021144701020757312020845734571975832769821496578420576069221979716764547113754232003706156383450260129693556152281453858326931901521395906979112184386820385837126084958378286852150188297399734074910791920926479162079147894031286625919571925258839096059817616191492510654645352345424445917457424337771308890764697836272398855939248743991604423535465604386924975803850144452797136829367819013066916792934623762181748682846771362644102380502628647356151024816889238902625620138567847650924456924783802947042905536449798047962354405111583209305329527217638835608130428601262341836149458691906911286043637423528304520080644080039543034557428644196429611597853287329982585808991707308774782958853946166913687667246106629760550670690545830925688826922306921363407827641831653482230781495467094451288283133031110686047707672428385843881925998839581782953311860312818711658344047278870128716236425079447957816285501293916474008038579058864874662129547420936387099177466789521142264318173273323821102046539052860491179319942949929719158762551483974815149385203230067566703791132226450065707216291148002007019006754195784198453420018870959278996027149157071790141309246509123918626842082969582613831586496089650185292987037069470685093271478301383557932294744271963913527766398875393713677317503792602827798554102025431228106003799612771938438074016452609346505785310659504163515287643412267146412350581516834313926490758828357452615484653261077124259917243936426367434455053587749110987575643316595215428482749962639486624733558424246395104260896597308339226872391173108038811889335885521586189094179542722669870145194982661917079211203214005053145404184262094161292215316135574463535359097157808886542788943422519692951378498177403518086686074683285338083006040879095406003662320500374589295341976034770728087276727367173541886)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [271179793743935201531046476141237637634,30830530399284353119650688324735491,252567355894381476621443718037472711173,3149471794041146863022618120711,30507200271690417996945696361288205,265862476112593790500286729158346150414,285803329829594543882776625237187826191,25962752094399687139712835882324498,265862232723678548598829143839681810969,32454242362093741088905258800255516,2911758290802637286683556647453,25962752089563983969351706162401824,289791500535351403257753963260164870690,25962752089568706389893164498194980,38332820851612734547911518235339422063663925005123134597458800951469291747556022705178640119623847941382652334630,271179956122054274810828167504234025512,25962752089563983807211123655053866,37321971159045143031472553543995948,2221506200552036980309000792616955120718387,4679299420362281823686195068083313406311886568880969170555316586951166957597463365361977458663196517964485173,34887794776707811614253449079099961,25962752089563983807211123655053883,41657524977320113908159717963498964063937754141247,42594189297145527381072347183256129,35374632025900666463176820036080195,4912455596463820795857493037648,18590801185190290831690275677169432489256350959167665767882819031291176640343312677928438867464788,41945152189828673927506035142103641,2733473160643470340087429075548,30830530399281991810323858977591903,30830976061325863755319075577107042,30830976061325863755319076650914405,180789044280418483373714350468254405225,3268289863133308068728265839210,40242687689799242288995239051301485,4912454387537965143628763894384,18323802805700177071390897963898238474931012893873084171639438830313399174620732609175568606597746,30830530399284353119650679734309494,291121621541477460303176515840265359993,3704068939758483449699226030714,2177945402285968896952347396363626518450811,2047303554053694738629205264566972849066620,22392612138036380899976930207601278,249914984625692740376979467473628992127,24015571422417713554258430401974914,1481004570367263352856031381048371540398724,249914984625692740376979467476850610821,32453915510862602248077773164024461,2115496342393490,347931316886,367262208663,455856722587,484851290780,592775516832,612105228961,631434941090,650764653219,41864280006663542030578308029223598,42837340469862738669863241236419249,43486615319706200879726026239840948,18290428008263912851375187097889978489615284293280110476070742148084153751987066975196760209920696,18423927198008969731524875954525575496777953325927401274192432248573042484848357009573195340354233,44461359499843887198057040104985275,45110475893359959425771834543510204,45434994447018386152554990564086461,6225499801588414,50986810552303882943,49653582334344368832,138791064257,138792374978,138791195331,138790015684,138790277829,138791588550,138791850695,138791981768,138792112841,138793161418,138793423563,41944676733798531495709248820712140,41944914447302065171209562179834573,139867361998,42269195287456958222492404841288400,42269433000960491897992718200410833,145236660947,145237971668,145238627029,145238758102,18056804426210063311091520250627044460605674828578502575396058629335621708898152540422698345730775,18056804426210063311113231598777683727080613486147351579357784472228598469479809415037998731662040,146312434394,146312958683,1255007116998648201488962269,45005300166602592990,46987046731440394975,48320354115847918304,140937695969,140938285794,140938351331,140939727588,140940907237,42593713841115384949275560861864678,142012093159,142014452456,42918232394773811676058716882440937,42918707850803954107855503203832554,143087669995,143087145708,143085048557,143084983022,143085179631,143086752497,143087276786,43242988661935772078342186262139635,144159904500,144158790389,144159576823,144160363257,147384472314,147385389819,147386438396,147386045181,147386569470,147387486975,147384341250,147387093763,148457952004,148461097733,148459787014,18457301995445233951540586820533835482093681926520374969761128930802287907482022643552003737031433,149531693834,149533659916,18590801185190290831711987025320071755731289616736514771844544874184153400924969552543739253396237,150607008526,150605697807,150605435664,18724300374935347711839964533805029496419019991814956566004509131780065373204602712304873997898515,1346896694981823225378837269,72129845778075440175787034801348492789910560254403975221145649359248306151390861398806,27313001374957048599,36537499319772713752,43567923175537542188611362084786969,43243642335384419916664407853503258,42269611266746657269405941041074971,43567685481380364176538565123379996,127614650230198544068040666104337928989,135590018323750283076860014856335921950,43163225779453746131677400647471903,43487744333112172858460556668048160,42270799756893072633023721590887201,151543675336351048668060146665005781794,151547569558994949788781544544769544995,152872903351945423021205300577623872292,44217594224227918884573400583508773,44542112777886345611356556604085030,44866631331544772338139712624661287,45191149885203199064922868645237544,45515668438861625791706024665813801,159523262527675440884594720916302336810,43893095480028267547037878207058731,44542132587345121000604190248211244,44866651141003547727387346268787501,45515688248320401180953658309940014,44461220852975272587126889360790319,44785739406633699313910045381366576,44785759216092179555256897719178033,45435034065935641765066899723588403,25979773156997534516,29294747940331787061,33871042882779812662,35204271101276263223,25963197756440607443559670334100280,13484457177441865165980960173501222469150882428643883595127074545774758672237498947954476942922554,26286993318058866233089087030530875,37159692081219635016118158491751228,30830976061325863755319075576124221,29856974738307892275633893191226174,2931520601028285667213412930367,37322020676646271670718814619046720,32291636424574613711617968346075969,3169281252668908119266956415810,3169281252668872081673844429635,2733434475017242671953838478149,4437086614293784211702045217606,4437010451524426632295009489735,4437086614293820249297304687432,30830530399284353119650679734309705,30830530399283615339959725778703178,4952064843050818288247934423883,3763492480381300689683561190220,3644650234838872628229737812813,3624840776211147409582806471502,3624840776211147409576364020559,3624840776211147409582807520080,3327718237245794467389037351761,2674044787859293618926168249170,4912455596463784758257938600787,3941811461496542637806823084884,3941850147122770305940413682517,3307889435804919377075756274518,3307908778618033211142551573335,4674761435005335321266385851224,3466384448673483194015612343129,216680227991626147811965585191812043610,2931567749578026538715247285083,2931509719957967308410813944668,2753243933792595895187973280605,4714380351965818014969986159454,5051104882929962842485103203167,215350837706835706419815510222974325600,4575714142308998702819847902049,4575714142308980677426222142306,4912455596463820795851050586979,4912437462133768681051288769380,4952064843050818288247933375333,4833217762395335503445597885286,4833217762395335499047551374183,4437086614293820240499064181608,4437086614293820249295157203818,3169281252668908119269104423787,3644650234838908665829293298540,3644650234838908665829292249965,3307908780684086572791647114094,3149471793893482829642153792367,2674006099871630507778622296944,2931567749577900431328611144561,2931567749578026538715785073522,2931567749578026538715784156019,2931567748397308810611199841140,29856974723800339718363196039795573,24014927634359034497631122274653046,30507200271690417942902501370663799,28559851265248772635984480359682936,25962752079892577376412472009823097,3644650234838872628229737812858,40242687689799242252902669551702907,24015571433298488742719854550979452,24015571433298488598595869039924093,36348603640773775629365205426770814,40242836263157023597555461481075583,36348603640773628055414814773613440,4437085405367964597072870511489,25962752094399687139712835882324866,25962752094399687247816819930993539,24015403004544226530929624579445636,249914984625692740377231688852561466245,4679299420362281774797331453863742446306395519792161736924850709703303407322147665601339446819681394848371591,116933601584033242607104381085009596091044570010504,1287202962678927056298359362745851655836206944544625545,59459674890208201036099136939375703364598566099826459122176906,4549711394572603867728902718383357571207631756,35374939035030261663501614721930126,3211666669366701461346791100682493295813825424,22392701337419202919728546404504465,354244615838900883189965544579389297555,303082807254490927556011996220332708756,2896563935180329289225474785376220488995733,265862476172014914599450145013847561110,134471353372573996202513605735724408152606538601368,249914984625692740376979467482219418521,353584789282056866021444330250694628251,372202987712335879953086845153663128477,36347989618887365047954577283879839,1481023850745019859579198114395175669470113,108163253709872121097190598311940256327146248868771,22068687928581750510445708561355684,36347989610424589072672802137445285,30830976061325863755319075576910759,252563705030931376126233574522846286761,7239232804119049745371730425634590856876680098575943128531986326590386,149835186243697974078465539039178142309465955541813314509319573435295430574866390574518125785003627444,354247131342993247830427383323773178806,1481023850745307100354381416260042961982391,29856974723800339718400574065513401,249914984625687902164655577960015369146,249914984625687902164817707546600707003,37484418632984506334753979539854268,37484418632984506334753980345160637,303082807244587407241764982834264806335,305740289611161948329642283204863235009,2047303554053655122129358605391571908826050,303081428020921273522829946884962128835,2232718262727528424236269990553692094720184210083879382466334399169792625296038693531091768261,2814898823222011153470953464510555282019270,30830530399283615249872336041448392,305740289611161949215212099532488086474,372203474579307724337596985681841820620,3479275619725248328983523385117586881175983054,244591987919657472651178308204752180175,40242836263157024156074383848739792,212690516020761455292052988652118086609,249914984625687902164655582358061945810,249914984625692740377231704237939528659,3746884554131760994724474461358798584930210773,25962752094399687247816819930993622,25962752094407951443202838046872535,329669314667782341296265610299314705368,329669314667782341296247582706665690073,150108592584295850568886120928219783772530334675536986118089476839811201328133189971505571910783374298,249914984625687902164637563561505887195,36348613544293942338457013966607325,36348613619248818930129712503493600,2880193821469335973430541766318724724397025,1677031144686099795064038543006562897466339,904041075565377921909525143115272847847696676619228132,25962752094399687139712835882324965,233962301564917945138891016528707687398,233962301564917945138872997732151694311,5620408538847735341439116704470729969573630953,5620457541502819598447302273178389679642317802,2069001871613459166340822378953902260655083,36348613619248819020190709665764332,28559851265248772599960081387230190,265862475865002155865607695309296112623,24015403003335005581424214561461233,196734749796073853808509927370574140402,24015403003335005581428613681812467,36997412994932088985341109347816437,233962301564917944991317059540984763383,265862395022569459364706811967602955256,37159860451945310204367207345001466,1341090720299871455868478214488672755377476238050759676,233962301564951795799709984695933473789,233962301564937288689946671139265156094,413046755310856746172636087601950401495400401878879038367494116351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2183562938367151256092363089230031598510258788518559207133380672383955755104637861016973198291565651865178935226272317259984620424209725908416797492159259083563059232203899355768654022674245975925456421386330804828459577809493970398173494059444725739373599451269224681055492784341760990050495926569196391144993934059678473499827309477601939809037854923899770851779879142158663306484716458854184078792247865537411182195079498677027592941637533975369709349924364327293927111226704733325813581080506850926133290475176277730557254525045641044992284027504351959568126802535543817038999750646412600401838145409394084928170014284909898415808720282197758415696903676762471169563815192303723162519169005920375244380999688336858603086699363314137077003019370576473199375854528077520861845673318638955003532863129835260695587867263999779126615929414552782208688202060382093597281880764031934611904895559440515059645375949773475551746058662931364165194815420643576261590450676041353927110594661446695610004144273279928625132444127250975280993937694449990250986481172190824812987721375760693202324504797431434948209784271950102075400061326171397938634444353302157422342899101940187057012208611923787311453823486819416126390491737497281154885701495622154741938481742166852676444164094107561910733215211350154127837987268039515094078924205211200610522998530397777691323941707969207704240177613785844274283004001269929269711201274310708976886394787690198230108337886720019359671395052581958876613692516908676721496587960091902781503865326127558342153432773447296888371087232123284590309713939557173123769131155124943833820611927234490114185967666884179568567768054763719173692330783167707382397770660751388675150281349265713018074450106621784643282435341535081621820093689389366326601157640785906251936723483935217470730475846676656826192056235291938937120284864879440259820349383163041998455229820933664289075887931632671241503488912360407657133289430452776313195098538454268095027445475198453423044893183571898322656127458726561811300631531448400802785047782275881255271199437708808793967083284957350891533337731646754825326813148286095544478818630756464714625148625029238903129378035268273933929580609815732024115376962699614270047323165939337089142827754903226428552395563097513340165018610396232611737530952797084897662922926620910787351593957188231354696502415505795217424203966920683076031794173986951387621383465614121211542224685644111836728289164777462126063526113013745613814373706629732698986403035384052112804529178825536150566342925247823737397627924172403540658384777049803558251352661856711334047205791120325006546640978555222038359931930795631054070059095119618885419803434602562195124345781468282902962472354377826302742728410340648741111464099705795412615101991613256628693706118232400251919919061486281407789218574426534951658871596403086964191123855759476121739366761154627548170553162401982345417877660977038895295224890295411867818446418150088652646452623180751516726273168085152961204607022980323374016131987506080304939341824917307079819668592873830442219923773308924934688748258668589091282887535783559065538868214356065298837089108329101038563691095483700400847071360623030234570445257025497326684556904426487439040687145801168032902473451437733517680857960126478338772694639528846479181367583098713290820184183399766981357115179586896722293880424809829336879826959226925800945942832480032271542654635693911047120664107745595803621686926033935354572659931455694482533208945561713140728870211252340330898152152683987714481247322191170774645925909635708865433812605164347383495567354669177413582307543491546737053258274408699640754052083690793467297637799224856344685656795619324616221494469751791563939489084823034895792757052113828046013711644272029578055270042108878573517489022640643191817250800117715879804548731756856346065412243518861100067949338722924934380238441965305101507174751857306564193665941450458021168410648676679364256403017036816428909771698000962246113820182962821538024332654836193521273422910166067942545559949444677448946910508839376424465933005960150080384078906166654195113567214126053437575583819070499818247000348216928494235353910342001933209952079010905320797160319035477442620692138457236125883234113586844336386476260782411172292553352512047087032018667270894918913357396302029025772274039819624060520057272209385321428638985619445534440662294696122184373651441)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [233962301564917945138891016524679582723,32453905642403350847595833979311108,4728248039213607473803321072649480717419746310,265862476172013705378482625205320029191,751327671079381300143742187551609514912241527158019080,180786690887019922300633359198328099850,269408099156990343750078204944663368059641247310124044,5268825141150053860269454464013,27098388731364037204309181976843278,4575714142308980684023291909136,305741587804222453913786439643521487892,341258444614200906683808091031364788934652587824747542,2931567749430452586125570872344,2482843722555726864727908406820889285628956,24015571422418008684149211246236701,249914984625692740377231704246262076447,233962301564917944548577176378059789344,45191318289781158529746954191279138,36997412993724048717548217946084388,26449272401930183902095359579624486,30830530399284353209722672281719847,25962752021863252519134941309998121,2931567749430542671314674816044,4912455596463820727671933408303,2931567750906282192812317611056,200727545010072261828227523482348885042,233962301564917945138945061925136897075,40242836263157024156074383580238900,249914984625687903935831243818115273781,43163374320168316665386566115464246,1595459959802725429652189596414422045134519129371415608,115653221465081413850323570381831050298,159523262696054630959053720231920276540,446096283949101959950210111,353583896776798888393265819896591225921,1030085803425866628615685379140,11683460271360928952060639893886023,52093929536524157817932,18057399242704628229760291206922659845077182345604813048637602989268722325027331352474197154894925,18323802805700177071390897963898238474931012893875641977937952088018915832440802254241399993308239,18056804426210063311091520250627044460605674828581060381694571887041138366718222185488529732441169,19148843016445345784024781799429204,14274088589428934525289160130143254015496197205,86177518678,1611651070329456825902422628406545120236633,289791500535351403848500148974770361435,7405832655303098032851550218666524904986062293192180733021,289791500535351403996074101564446774367,18290428008263912851375187650029689526480825292250830674370299326033139530082178319907373043717217,79197344866,180791640716103037802978328794078909540,247185130998707378349377853090099604275864593469819940927577156513052671217176844929635431,36348603640774365979214358124205160,285803329829580036330057194135986017386,18724300374935347711846298128527370095283213967514258082892533357037067003402406796509900866622572,37484418636611283793597867063972973,271179793743946081863423007803809993838,25962752096817538851017280993006704,200727545634048443732645679314963469426,36348613544293647100473241506714740,303083537579696611560004540344373089397,157129178440825475785569305188822543174088672089207,40242687689799242252957645939315833,249914984625692740377231666862328910971,24015403000916416018380011912565884,249914984625692740377231662456496755838,249914984625692740376979467473628468352,2901971893925831704530549098773975979365506,24016086405474498940258565040116868,372203474579310141894088338353777874054,24015403015424706445376282910921863,29856974738307892383735682780533897,5538029581334482057611360855312466532440462432750572321068611424975686602297151907972457642989191115529916132590660818064,271180037271499730046202059479529034897,41965017434389698994899431035885241410077246356048445281603365106438444180,25962752021862366931282223063635095,24015571422416532836517127920325786,11240925983341441521007394059237973753093756060,353584464743682867896637870471059149981,1377018814961397298710094143134070100016189727008232606,265862475865004573717246933364547753119,30507200271690417996945697166496929,27098388727737259745465289083917475,3644650234838872628229469377701,24015571421209230582608956893566120,289791500624483086086589599843102626986,180786690570086717552731123186665788587,29856974738307892383735677411693741,4437085412451604391172205089966,4152127990820226573958276153550868164364326363594021326639509989856434,24015016763624011405781651561878708,1685199085051895914015898220603048354278323534860921597487499572253880,252563705030939839788697532302248219833,305741506674584039602324779197553579197,24989711416483701102559725712348351,24015403004542750683297541253534913,40242836263157023633650230003930306,180789044280397931634582743388680099012,372202663164052316589805480618274985158,24014897915335315691232747059418313,2047303554053635309039967933707229289092298,24014917721167018437698118224188619,25962752079892577412450068075025612,13732644744761057487684877235055609299272695569891447608528,249914984625687903935993375598354666706,37321971167507476194809173950993620,348267877318712142683245419468543038678,18290428008263912851375187870993425574483927618990023567336652785967215079111635443671469435163864,11280538133259982205459231384879482356524236259778277807321,29856974733472189069193388112516314,305741993452420571576293064305409397982,351586159847331051444157930458828608736,353583896776796470836774495817057768674,212686865157322237048653658938628543715,180786690570106061398862620982075692260,359053624936848659371365607,233962301564917944991317048532981880042,455767690506018993347859693,2703702151933648721566110946542,217345736814120179819906622037365912328050022169794829504942781008449570828670304318166257,26167211596150080562374795965342178975921635113407418033432789993327238293188680914166,312388539099347892855931011531362997496,2931567749135250637747737105657,5110308364664699418077940552954,36348613619248819020206098801792252,249914984625687903935993375595133441277,271180037271499730046202059476307809534,271180037271510610378578591138880165119,36347989616469513300632327317918994,29857420400348812579478538015905043,22068687851210498055109441380160789,233962301564951795799818071074105234712,249914984625692740376979487264837768473,4912455596463820795849171539227,23853846944154740722340333189535005,1916619174420104949668499079423309298799909,9220546855156625615821563300950689968967005640846692324647,271179956122054274515806374113321948463,2700778631646068291820592459300206359778610,36348613544294975410161736666748212,51226152803946555888932686454680995651728532746711476630492489,289791500822568000662839593871653606730,571203542524692599462564874739226372840136171849629118276959315149329029214129353711101006691855639024971,38332820851607812699714721343607304506850910797584942779706460827860597743238735727049041493525743574965674087757,204715715923878001794837172006498735438,244588337056227926256715343369412842831,196739780002075849433127916062397175121,2901971892952276043554826052449351789286738,2901971893439053865579837921443282954589523,249914984625687904231195361362805298516,135596509754625869021627462265931699541,24014927624687332720740317417149783,24015571418791378817263514471896408,291121621264178891503251301274023040345,9024291662490232695854643721978398610828715440780866491741,116933333969600480352173641170382078465030152787294,25962752094407951443180846203278687,233962301564917944991317063940371912033,40242687687381390667784777257948514,271180036964461581656105927390750479716,212686865038518680231740483573186860389,33103031826998123924542678257800556,2896650335486922270927977336381814061733229,271180036964461581656322212317681587566,25962752094404409668342884298429808,419653482198892825481048487299323669551728428694424329413165618583,51226152774011348022444964030089298407989885481002211694122398,1595459957349382108992000183049648198050710214917854623,1889951266055759183108692654383731530407911302631319012229260254578488753104098736,149835186243697974078465529991816837305464743081013918988464417963053325984100897820335689875118658994,249914984625687902164655577962431288755,10691910169163352806344408622477431478374183553507003209141,1101598103331327233380693813684216313742236358567826875,30830530399281401352353118770599357,212686865157360924003064914777278813630,25962752094404409668318693969139136,2341300877396022094652780702639967132095943,1110803284028500319358856145567230467675605,265862475835275876673440246468148991466,51226152774011348022444973334928697460743391780780249581917680,33103002145452433817909320525551090,1484751216752255256091258211002687283157442606267897332,1484751216752255256090690303533785036385572083231888885,448738520961711468256151301716862124732426328861465866456360047193397611992575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20013356807895899886794046188189300206574404427930296567527986081608073279193338599221731736390986395016154611510249440203385334780317946494633891339314022486221531573246369949489054495535527327502658242665474195678298100355203287167322257686480333028112744388079375081753662588986835536278241637871589873114233782785294594344463033989065468250999038139777079932149862841224162932213521211261469732328170243399255350587304464531649525799410859059173460349638576745623640865895323139786322017850552151980090107812129165974078628344536907815551461787140288851686660434693632773159240541620797458091877050662784620960167028803477584667458407904678573719824462247155915711364479253548018412837636095951258987246761874852383472510489689507450986212061071454148735638865879316780841953871026856268848923530926838582291470061169004308447970035276855958233132220063011825802563739039202804808043936682800222722914552776506668040520280270768323311507614015458608556593494211594978966286217829799834531596406864154773215125396522902597029925497061271476138886319139727198380094546160478515700782760393712103386590143388149712863972386559487438838522732301880847592253207105231019529016284073912551617502382526236690528103077972543058246623331998556373443494160380671334748389106494406290206725404356333810275468337244575150775856812681122442334503787817228245092169023611687748710313027594506914982850560381675984288978320678692868930058742541592085409890131155487430931219531408467658834859984113862528628856146177709541126320747756900815365730338984698875987982001014035703540914725348913295963964153628691366855803010462467348566221393284495910982138019499518625402063724248951545617566350210572757807988475257709351590754490078492527007396964609782696607358383795291252487733165784887802605702224045346811642851122316317259397063072580142757707039487358198887940268674291917441373537789311896839278951111187940620516827396331116485963764356568731436446993269936622159860776269076352462142564915429368158120159708089100308153729221913403731502612015890144403083438613415644040518251429252385326460547721684219028449198454532523111006097282678963708067995395654593852997577055246574582209663264820991002197573366128027397988127950272153128498791589625677238438491021689624888862294973640772384943613453274242331823562319226912324976969281624548659846904609752430361265368366308900594093471527777965939237913089067774792373758424787966459235681923021845809496954165118282385010761528242992994642403587923871884820884111032174991249958467278510437127403854673531965665157185884334827171377731332129427546080004919039225936787009307768757603471174174147187316429444889459818707565626934694972615763234810983382344530177255153129428768426093637496164592912799087440453525094943775305948329086544288374827696328470917958702164854362936084378377498101655990154597912823880415722498618073294927238013744473661047334251875590026696928490181372209468726328899613136258290760841538704278142324556131628324045054641134799157793318110376922328232889234376437920554034184158988151850335047424998939799194860497276624504812655841687459488593944305797031646452838125504263725037511327590622810616053442582404519476286525229156758480025158296089776372888906892557684462138264125552135411415643104855338751420599509378059064531379604795446983126257187654102086072953813497393361034598663290505642571094730675089603148257154205313457302609662352586918730386012415059217104338799760337831836476700225369437044099487809755130298025233252527209161231399386560697149785564751971535385891223536106754817468836908461197800)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [271180036974392908297564157524103141101,271180036954558061341822885191557486320,33103021987555305858152680596969230,271179956003212031039557772898600752914,15482503043414989445748623822886993638058254280876121319207258044888069949515098068786,244591987919657471765212120125478967091,204715715834672573900997509270903330612,354244615838900884223001227105633670965,5620277838513471104152997434859958932336875323,28559851265248772599962280142051133,2918342006501010074058212544765454460196670,249914984625687902164817707546600707904,2814891514334511264904423498508034680887105,2814859607507362968965365026380577339709250,305741587804222453913786512211288921925,2253109510309658361462819327144046316586419098092388648169718179077085617202068751071296395080,151203619704477460865871166997845768081068418917022310817979625479422855201827629328069464839685445453,122688149326,36997412994931793837440328041502546,1030352308396727039089006594708309940007344838185614847658712850291030884485483485181141974585496897165139,151202217946687356531020487233813180269311442342075866397651434632377882525283398449424862729832011604,2177945404801314537828400712023808433198934,2482854357028740152473468802026570443396951,4536115777825355249546074101592,54455112777958980425561,30173966186365646771146186148165686720871599218952455796014653088413728381424423442266,27422946905149826026989546490664795,37159692092101738334143883918808924,1426203646406363384273394833245,21905774902143333542426947486848862,32291319492581300620417374741436255,32291636405231357677767748917237600,23853123972658047252902510973785953,26286983396404664655827450216945506,21905457970150020451226353882208099,203386325559850936588295129537867519844,203381133114390030497484927101755823973,4912437462133696564074226685799,2931588309728765365812755437416,25962752094406770851597516214277993,3169281252668745956693143197546,5268813058533514346204580943723,5308427139790646515001352918892,5546268806876909395149768038253,5437272044353652465894066198382,5476886125610784634690838173551,5278687557543279717963870377841,5427395123654208079483262867314,5467009204911340248280034842483,5397655544949697129464526444404,5556111869978225804651614345077,5467011623058127387116320528246,5159874335076400882013458012023,5556114288125048972284382123897,5437269626206829298261298419578,5476883707463961467058070394747,5318272621038750063339484911484,22068687852418981315028874801878909,2931588308253061875310080956286,24502874146737336648951355551455103,25962752094399687139728229582411649,18457473108456721297103416369918449598336274085799139544579091763707863719320305213823107828553602,11683816870639157026141793046501251,15578039514540277747539672810264452,11683836680097637267488645384247173,265862475855098635551324661907005347718,204715715923878000761675388690687989639,41657524977319446616675792362226858838780171884424,1611651070329456825902275018425158424860553,1377018814961397311337922372282001047773227418799970186,1377018815095212671564847581162046185396555404418619275,14274088619335996136739946431877354068587583372,110356576607101797108096330946540970069349691234190,163707363317855402327695093332853109212567240611727,32886730854124797821054468377034102546341315057552,134472424723062406418541725303249061733913276487569,10293792992105965636709821389463325894577831738587563049950695464483883650010906679866554320119233570966869906,26531462013442404763172195072871588770916595752112737166283313957281315988170069022614,43829788191502278694807,55635704398676391729048,330041766593454182076880793,41863646123334841000422768004667291,44461359499843887198057044671305628,5546251880586926886283386460061,4728297049179121278206568344148675895746467742,1742442454764274234044086929946928127186847,110355506171332270396523925940045996997198638978976,1125555036029861525368843176385582271386229502267889569,204621648596380969407063619046824943100202048362402,107872386159347065404812297706829627713147262336835170689193891,41965017434389698994899431035885241410077246356043609283158967218520299428,10147103151055498112313071905519548831585266438263909491229705430081379778309196791049824073058284748874979238,43893095500582367861899587016169383,2024940593141410858820053359167483629166050234106271797420222457157335562340225142723818559405,147921341859512838644461733894020320036669563189030446588737116322752604664287299014297050127543867310,24989711405600417246976269611571121,40242826342710419674392322165348275,24015571433298341060680873818593204,24096770410863733460709688764012470,388070205934956382462777273,33103021952493062383989320865028027,233962301564954216012694584975422396349,265865153430275555696502343447651555263,200727544980378624075911516424575162306,3644748160043960782833118091203,29856974723800044570495394712688581,249914984625687903788257317617523234759,45110475893359664259779680321902536,271180036964489387983281088936362645449,44542201954304300019425623144568778,122050105807928846778535973530233553192811432613836,2901971893439123215611988925883110001842134,145740966359299478386796317167795479737438774340797664151507589132548027749619458736944747513947199476,306407743136480886680481149795167541245,915007400988885596340341562711011732937834259290832739930083497983]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10208808822362065804834068142459330082739015490854851425222952047119893237167605375072405977583590272601050025262409897582761868507210313681754203234750636973832199720524663258155724433105785591637892670421981388062342508338943969367512717400930523500322468840073187993366116012838266646518663578389898303845659375314296076452196350641362505848973334581525645703461833234919192021651996675766250280752531262338220000946188375152608709502193578329116009753653551828177538825466008915989276682865171288874831945188694863602695640511571840624542337536263360184053744212427591780625190106954760771601874058279707551591618967508285854031666009853115685757411152529735461992025265271124741374988414275012999056726114328363062601610213408997016953444395299140304226890951015026889317622145937142977211143231927925483812283995460235369782875067933678123664997267430200145417830053451456434696013984717341206375032702097892613420869052649836635780425585278924932574513204206727472817493025693049077721292279934582046241187981839168098266109248460778070671440324603157298114063167746518885958837392780975157881227296625389624031750904859927635324690972855893520281195612948190915540974766623541437753082866862739897388008240310819489839194487899889359655864520738843506724712193922441465800915892608813699417778823701368873937596461013032254177270176347704109055743232386833940129876535185143856978878551934896287676972893681901814059850650072753116863626464386640632492153957519701229916432773602531396354045481626336829534318741307539035703063761699906989628735384256336594947798701882434800129800873939745006058933544999830210342138538191422974018528286011662856452792015941825200499000695651042887154916168683509503061511614027896217303500990122734112521057858043853971578309152403654617605635870767788884478738412558256960821813068489268739309512202816557751762484952916670582129869908299250830352388603556440737942585918246428726423547287057130115610664366336013269536459010618289299188633390423347166763800381354836328127026150068893949417791507337383155097185266752241500904204084736035630066931596630608622686576677187463180402822518521419272992668790009193479537346098016287804214089252106373288013801595270613275999061058578007610264655024068890318109712532079642170533313210920205805284660962824273490010717633600979527328073625864130995774004384845412279604548284304945885385832080692125199389154364104024688264396695017972233053235151572453051601010883832059204361893004810674754124877940804495022395571158070365415572505749351804053392325516552316810932491727598683583956586565333171284421854594158964533383562402341672546910873550266034704529971666461116768817137218032613516680970684867246052551210344686299126735031274988854925966994182794230421232062887101364616163289823739453601610199591915702323341555740714257729602633766494606491140719201776193774837881996088565639808645796746315833163635135232197577669185533779414923856909623793759309217942339436612726613899977998641329180301600035831214571996357626317231803773904738162943339435235200395339496460153543691934499781319242691136645460243895867979911931723979836593265254250624759157115490646428915226478690077915619996375462413733583467448259340923509364516411821369886422930564123360494236)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [147921341859512838644461733894020320036669563189030447319978573160643220415305162830411699541807241249,271180036964461581656322210144965105706,99063207979,25962752089563983933311912147687471,212690516020829162959677139914486454321,212686865157389942945264271735558543414,2703710616775713404783830341689,26286993318058866233089091593934906,135618056532608397602190880505910867108500078064037617316858437890744428223418928708279231960934619265,1039013191120189334805493598112908070064258092967640062609021128090837073793919427807298033795,27988463682611701566361791502989227950898891525018798834606364127457461060568563882119,10385623761770341198625959405951113,18056804426210063311091520250627044460605674828583252634123345652064768816890226641423472174340234,1053713460474265207640304190184732580617089451913910483,147921341859512838644602547025636421245262467761130447456396638578973766280754703947101998948382185697,126832664931636595295477562508813366595370369291124101790030486243566553234215366618618082,39593719909542588390183142310385893,666200294627212594675508275348272007054174838329644830374427083837731762423838862645340908536252228650369354260027625,271179956122054274810954279288916678891,1032592053138904838824626102922922025725855430504278361388862180854635859798945439753162695351530325907692,2896563935017990779398043879188531699063021,1039013191120159697458844739932270892454381615520661035743934126282563316741518053967361317102,1039013191120396841467516725482855813448569785679471687323308175019678296099386612505991289071,1039013191120248636640212500067333304177835605523940897223089013562205213083775836643750156528,1039013191120248631209145344000551675479835751423358881676698397367188363405501962356502141169,126832664931689070653611552823178672385031400761230538687293511681291679604777911733819634,1039013191120396841464866320064561935688872031697942401991468806431350406275287091879237228787,1039013191120396841466854157833563919324976049116693092879872868558349938990091010180506556660,1039013191120159692029102719164072248338387675819664664233499532953662344677139885295164037365,125775428271084842667460304217739705263821883280784565176681065303975598595689062167321194894293309686,1030352308396727039089735140007056855538358679051931910584860368511349548411929505986506322731090632087799,1039013191120233804396177478180439275925985087969279993348598571730658021965048319145492453624,1039013191120352375495556489964553012614633984386921741812896187668234426531072422190243748089,126832664931636595295477562508009701413811643319579250875440429702729948538716330699888890,126832664931636595295477569092438533924453528186542794111773668777032218762317612848355579,126832664931685451267399354302879521000101128892650866086530761975855967494474563802208508,126832664931685451929967003594773644593837691671245309521837223304213076790076889286940925,1039013191120100402860910424605884272713230802243096008781861074970747152906280422066251471102,1039013191120307905904872609897021806752906989385281811073318744028413478359943530852049328383,135618056532608397602235372711574568228745842230295358869214673789289660396825201231758470056998181120,135618089923703614071821536111831973062675463644692650727317225801937804103937456083462445995013544193,895967623866058769047728880760774035003752383328431047875649290256114926832757276303119902866602023033090,109371047835212252081021591889742924194793991909352958721149293637599621716951487811776184178987604227,109371047835212254509357704456591513731411428639911480627828838111128881436759636611705282050119538948,1110983119115127993157512173274930984157010699124678511767002796895246365735734213262667866049447324653829,125775428271084843942373818207994651175995563815812390841505070974827190988457680694968747898330781958,1030352308396727039089310181192310231487094243420294155746314587695928923422857573461225511669072920680711,125775428271084842667460298789212526673784679656701950237860357831270543188904539523568741810299836680,1021393329428015820257908920294647666084795336623455815179275584776594168501640361809295192619264864524553,109371047835212252445272008277441427825660322692114433336226295856204026751349408079558362593142872330,135618089923703614071821585867128740754367376875141920398274090761798082069805126266953877495832746251,1110983119115127993157512173269503229974011502464198621844720551214624335204532311823318291799076396701964,109371047835212252445272008277441427825660322692114433336226295856204026751349408079558362593142872333,135618089923703614071821557823732169053164263967127515002533510537364455872990005455733678041550919950,8367254154674305636227892126263142414744537104948858110273407513115240050629672351314186593602114020985379087,4991224191936920134811245042514649717551943856527359833415264010017785863748869738204073520355225696873847056,38015338325884277716031894452715881103008554230599003723654023835153146936503325207580204213642207994391990437485332446419217,153116062330872492450773051158740405523965435424326287468808930214691755373310055049450691343144818962,1030352308396727038592411903607221096051808291449324202008588334795142220278669015065487711844237291133203,1030352308396727039089735132596363144350122171943388870028834265902070529810933407461220946224650335131924,1034831797881082648505617906784646676678395491154218655729280153129809117769569365120902701156119143880981,38015338325884277716038614233755095711393207650566265835893730109937208608411134281325747191743998277072113875843441523530006,1030352308396727041576351359113981750742285119212607155112442778053670255157403492346211501331042789333271,83125069013446640536068681567296302214280017432040334520254548097254251972127380462320368634579582243509702334744,1030352308396727039089735140011579984024191342935493512686185260359731772320890255890732335824715175270681,9119521700719049092032260790357188689212097702071768287404354309028931690955725908367918787614726106948671770,895967623866058788940658337152239721219042310406664353497565762482859561239625741749295223212120578562331,150108592584295849172459450392937107957158848610289474353561698156156763654919547024253015992303720732,1021393329428015820257969539761061566747155687530950945214068121471541272818886802429494751573441863850269,1021393329428015824734850090826292622031393335438506697204949036218856038021242633695898982031313875343646,8367254154674305530292571729666392763885011896038276175512079558404039973772513879781134828480257222229727519,27988463682611701566361791502989227950898891525018798834606364127457461060568563882276,8367254154674305599553287198297574160919987016374605597997691500476942419469011741454992806005043836202621221,348295136550352509404691742079052192040,30507200398628662128219472053147945,2482843722555667435134981601133584575633706,102286268715,24989711416489013764852949767592237,2052702877929124645903210152585007542147376,180786691213895330036846605238414874930,44542221761342714561865821410531647,13202983128245516506623520665225158532456880499,15387285077501005219656992893686658209607994411809585450892609053726084640263446072433874670033288,4437010450491282843585693620617,10073617124970918726767956748228109709060187432380269546321036227250946213541318301514344224789862507274672522,1229689590450551596420787758325249467604674182613839444265838625869660652965459280624916554238008341141899,38097072586673880139066350862959487071720682755578362836907645856301381311159438636165019157433650481491177598117968496138729,7538441220349301361359957827308751987674175310902905246986296020348544103278122129866454776677033821905607744776798461514509838314084388815232625037446500948479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6221827629869717097283551289235816011224928764827695779435660228303936908906429807263049078240490445906957222652963068135293565361310069115449435276155802823399522674670292172038975887242297015027347132019661644051923962584199811526220627043022514220196018736220668822490559418214235785843722987008341385925083342788533817040588284220122000749375768575337396763797813687759225012132138783275423479062189985899869110102334320632010899284624236415184159931420172877933751279624580851078567491239108731381392387307511837647195797037922199450388346023567693935817291575578597318792612716670254381086607685432723263555672577215157448614711724190735543566793704180402339021847523273421108702851171954077557570063170468269384750040417748994663287360234472992700218549869311545731189228452616437164935075649872399714337957179301077440280792936891606105539244687181647026680566266341643634618419715120190267241719065756311881418223591315593244694862077884892211812203563642047297579867640932684291200683673443539076537954381746890830049012540854046302454083018439758780754724397393129895361102359809799691923634180786976397409029290669787606122045666829765187076775318379974563135585998932558180599511367699519361974157524608000484719479218135713605964833533756703612010218752565227578314632143520261651963271251030873781286807678531519974154821328190138979199704609218221363369306756029373424023941849853593209431421980158078799273557273618573990258947347389014461162135579087850239459351774700020294822799425145207307193868837517140391825988230668762605397561858157195870897266669344949639181305261681960921387574234511009281484171384099748080861127822504666702165593107290458316347242826319602866442909291790654555133989864512732681396583443895291923199644434745878617677407853885646291899242631283170462422912176644515336999056987022475813043045531221707460060963903740879046783355263448527999658561332452161361426180772050181218492163736963108352018340095465433514924013895946478011578373118413730545331730072173392879875784223495075547485063726021052217511087986757258687115579121727097312749521374649295017503197848127745933472814353978219973652952921563778102604262891099020572854539139068064791589403412170348066682523760416197556962645919096032832884671968125058329833714946086633215801982576639653674829598316848659828355184224162506759945037612545771087535825928884229339360668682422151691495567781199094195741005510806487238855870341604186962907961228890989370922635096931678141918213587406545286990653725662947344902135064064227758624535832139698418378617978150446042541174655816326449637701613553313104817376990319631629292219747603546515004288866333948029336901333668374400874797551882491644421243324909205233220183448027454983488020790882867366479956670067463386817176904884664825295979055033569230657478349549720140624685734208991502709282157959126527604549681140692147011113869848699322020713323086444636827953331744779841237161296228642925925401140571818751196436690866258839283655791106681936261843178272106573909329693470562114244276536073768496346706482122972695271330040900873362197513372644)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1110983119115127993157147737568584090509233021784934015792235715088100012564765974251744647390215341709877,36997412991305459100454209546623581,18056804426210063311091520250627044460605674828583252634123345652064768816890226641423472174340702,30830530399284353119661683441015474,252563705030937420756268510750086437555,36348603640773775629360803890109108,252563705030937420756268510746865212096,24015403004543193477223899436587719,364890367446768142612498218911770254033,25962752089568706389877770529839872,1032623221595244419149433691807520417823470500988449642938037805522764048768596586279602898909876812094226,27422996422752135257797150006942485,11329021263305985529095083601888864744012129861820592855831,45367538330292077015920909786117721469725975624431853088796745318394548011773729532668980768082217861845749846328326045670168,271179956122074826550266030353585806117,11304204977922677722807188379216633472713080339415636745018,960911027232220818239393647272359377425656651473591102,7847263242607742227210763747446380634049648053007063194435,107068917050387563242925899095298320969759679980099353473817413,343615416905822228274264701989685369680,641583213152663928524779409093882100278363237673943603369352282274594719683547352988570684988459616823086091417525075,40242687687381390649757184340433749,135618056532608397602190864221875282058756587242091631417684266184587525399822544870464850672905984855,36997412993723310739679069849525081,5538029581334482057607533033044906516515900759579611534110766533377841633863116873178504869826858232421198317605248670554,29856974723800044570458016686971746,567691822081544553562399411347997501280277863129129283000477767461858035433186799146827270669830652209226410266565488,4650381185742107236638832922703303917437577839918318983835164035309872838700538275989879557537630649411664461341462207345,329669233399483758415451884721966324602,244588337016604172855156494590861155197,2510167335832447547428261149052109513595774,8458994099313908439651337642302728373023073892337332944526508579938862457270249085673057826733181183738354563,8458994099313908439651337035144577234746207694919173798435959321244560241814155156876454260243363365948333009,1878274002845327808135133861351774899917529411534627283913025212919035998375126319369809927125,2069001871613459173593639282693170227157974,8458994099313908439651337035144577234746207709729719224173241728024064306837793193760746881512073695827434456,8458994099313908439651337642302724753084654582912696955560848732904938164835787544837103426149724977404943332,11304204977922677722795886777107429416862041163059515464681,567673484587659574785013784513660029121650366238440371180090178631521034835073095499943604103532087874411505712733175,1878350091175222706812621019941275924122090635574046704139921287541325520195934950542039686143]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14365795892122057689372896349026526894668826065183522979370233588476235152953957817153684526530274777337006528866325175121173454799471848064805895072925156512087589524690940193038936506639319407702347503203068000441425802177304460144145620814822484828179311214655650681618420478410619951571172358218710202703873421225457142715595528426593873210397796006044215545006180223255119260680458558598899589461494118003793941845881821132840615483326835602289487816545282313491200056540900749372583985014469025473711829775648733188240110052576675272817667141496619253590660375481530357616917650249685974912986064647032914996198969127306217719090147849248834595554365541894698208749238287305935363523396048396347794930249679358188192668693421713430828489117301143925781813080226652014738811220560864861982401081753056093870831103269087006000824874981290034867434089598547944189949037622298789290512189824777833923500615362819206922403623213730220625093780129283575874873956844130673544377021276985124955535093024867163232543928128447659730977266810239295255253576582663942638308378187664102916445311260992223443445220536810127262738621832187311946535640480492953419284626980270721346503135540087214163591034151026891648194440634790851279014916805791430889450744419449265904418857963443344212943102953041352885124919654835126226530040671972628969947011872513205902927772718914919827268106743049580932412403019040209023977596068849879507977200243226578788829456606082363066274467276698364942189413786323462743205002196316426049924507318391468474720904536798257243011596963097518414934280106129699943011738607973137658716579496097611172868979771006336617106487545437742672988066443796872407505725854068591026289946484523923309798814244075660906823803497189914625033745276022923266972303517200664895648578247862965023508008437533083999694040061703934864382140840791533804433640660999576523248635972861363002173444585748330446678295413249599395726152782667251753610402860771433691312644343062516676702299633494605669088257585962761918643973750863450287499579830988007476645091671141003951664141571369123615674461950796398715140647018805631126174890268704853414425169357830364463486643393059312426981029988098593190309972596323320710081016201730145375270400555871926032709315224534794863661156327271778192991713778039144786040508263158052233363423807950634002080874834291521763823006938213183990702835165859222847111082727467454569040097373530629309682430676920721898864798794514041393355527011447694258382786718305323896215780220322900452069840353871128192380598569194645396655995265410546615331231657777150883922019670144591682413348441894220524255050755907908256724275755345384428458018848711871314896994048456161957634035067821867956272028541746026649521057091899701874423160411914808753813143941878355350466159310333082394681857344913811464185478695236473402245064246836127090715159914853310269079478071358306782331209906708903882095576475403476758068417498294848032134713046138880284)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2836646320513669412425570823782266377968660,42918846523059568028655923019422773,1229689590450551602389759420616883330463457659283482813603790859411128300521018651086276522877508638579769,8367254154674305599553286833995265728250464899173983424333732591024987429431159042735811016558737773060791355,895967623866058788940658314908397680487722423418154849303173841806367796730133018367144915433506163760188,34753566459996380427636555832741417969961038425321494710164553,4922357907851473458932661787724,2204199759058845619028511750915960800465463652572556274957428432878831287099351979644524207185,29856974738307892149493521744043092,38332820851608633119013825057829687748880474623880880035095583427686451032849777072133224046670810902356580998229,314022468416398081033993376095010347539191988143078873073387215771580983743352118459631329612393904116121392105233494,314022468416398081033993424986857718985316778438707688387344006047425168630606220031644897978904055418277540759968855,38332820851612460907922886411916761329601993231003307313270950265243822658587893260579001731717885304399881935960,314022468416398081033993396468354414552928863004668848055157280736662652758781033401838841732392684776117130168999001,38332820851608633119013825057465385456732172105427931167764889740508281485574370704925819542847130803798525713498,37848026685302999423092660892561399986432548078010103755220975777969490187703298268025807730883174256103323665028900345453659,314022468416395841289251247182647829335467912588797695306877241982514426968856180412734148128474522289132308443274332,314022468416398081033993424986360395748906991796552306139197185207324712479808872314204434002010895921265007384435805,37848026685302999478141107165807471873513364449821327222894778809002706456475230391513884340749169971674530694658460036996190,314022468416409279757704314010397425920782964141042539022491560948092981128380105782716540890362155865715374509104223,314022468416398081033993424986858022527331188708875019551860876433527715015575605097646576297386149502512160342908000,446097317110909466358946922,1666142772828292549905123092986169907059819,314022468416377922510927900449648908470890776974479959358117296550594912051379431803090040980692053386083168426237039,44866740315001141342709766756211825,314022468416398081033993376095010651081206398413246204237904086157683530128321503525633007930875998200356011688172659,2373971310124390039708249346692825772104820,3833341185253671335851539014318062776576994413334668251142672482802964475438192253399767161343899259400270737470639938679,1021393329428015811803292440052918632226177410462730146906113570771454065122459379703757326247463737203838,41863883893663349118680576018193535,40288013329350044785792,13069553010992042246355860416995210182237063697913593568396,249914984625692740376979460877364010125,44715231907040337173649,3733735970368301969457898134675,18323802805700177071397231558620579073795206869572385688527463055570400804818536693380595475324053,1350399956664788437805505026556981518048410,271179793743935201531046476111172377756,290171713678002073629924509,135618056532608397602190880507015240883799903297266459589375566531843963388971669449108919699378379934,2572472061267243183443348715220689409935760049278702911653921815496229273724741342789448542489083276151205976534930463903,45600675622578395651238,303081509101040876746742897576557943975,16714488301824730090027308998466729,250574081738822964200127396881602026672,271180037053621070811828468729099590835,108163253709872121097180694791625973284947055877301,169708076022960475622626223186913448023683832634919207445809330010300772764270934127444730520054415542724824008070966182914767921814108740793,93302371917535104084427713125897463080745744654079095901487877361557865599836345165482661638420952613824845114533814579659756042179775465674976119594173,15578673360389326224006584719940799,5538029581334482057607532932875698421597409133841778941503508548191254642822066089701499532346558411539885102676115037378,3049099504547007381474554782094352685538499,204715715834702797636837746145348459718,5486560503535783591158812091441884316251036872,8337745602109650680704092812631174513895288694562070043849,37484250264677715803402317576215754,379790538817814476585513015839636194618139961173671739179950092898673505562289917258501707692229233351285329558571788010747174091,555406625929409567760572181243700776639693,5538029581334482057607532932875698421597409133841778941503507945515919279542250193770015134145169372260067056812166323413,45367538330292077015954507871461903641941836541471724413949488308100270763574491910721046223017746184672503774456059464359127,47371563053654512606433,696967412583814226732186496665067318254821,2941594590952405942802891414760,3773350051625434138254670109930,14117824871366348321472746102398187,3179279078495198955583523265774,70348226738662215791073516842042505944807971941478568006606559446082312460241742343248639723323980161237502762223,350926332983410195683655685715863608561,2341300877963998888197227455792690379529458,26044713632156326664020482336890101,2941454345225658593522458631415,10005052861550576072360632763586792032583479489544934530297,2232718262727528424240135211185264432722209258448411252033262533450743743433735151179101674753,383165177455254058511779487991840815487736376153185547,312389269266093624316066273632409296140,285800165773683075890510620397005118744,1677031148742581776241253940384222216330530,1607519186605733576692537134727423810386756514615500068,163009530339852163345613347830338404609400448122063603036571553821800392318968019978150299371304455463386167787215846579733087772203668315433,271179956003210821818590253090073222444,33103031854804450847416890883317037,3044700021336636635558640740400752900252836375425737101176446532224786176291910987836677699600413238912098141351061640700902466755886,117299244634937572902422251864791301887882577419568,18418567331989838239479334831398195,348932491296809660466281005539713424697,140914881526516225318308131789267148091,36348603640773332763359257603644732,249914984625692740377177623666800467263,33103031852386599208192030580415809,136924845225330047798064499586089622851,1306769369710537197508372764816465495629134,1034831797881082645024355251918854058682219352456712719987228220388686110951922477588461009193570979126608,249914984625692740377141590459922816337,388071239078751689385286995,2814896167119304057994264879638778559405396,43243087746711662707508989105642838,19473212983437327904354151263149399,8367254154674305534366643682290898060277682354216050999426719047997416489917923200948026040960766807350811992,2052652361666616801837239256099342342266203,109644454175810130453528644011807664318691860323498551085534211075224278367583427576690209569911184735,4035079456979211042536275472250914548178216565155699388647689724458016149915444814711229695217743580623152583476882447715,136922167501574935201461389091970489701,26123742508572972948839,27259962848027053164766993287930408360907498316757289486752743610933405095122022210924,36348613619248819002176310619413870,223313615651037619525986905045720080550529365680034596183642810840017423732590014448835951,13167719555614527817531649824205329782929833043260092816752,877118412492851883641872908759770636015395602715381948600855666038,233962301564951799341646976434484288887,2341312180296284739086411122333524329667960,330042799611146500409761145,1677031144848408590703749141223767389379962,9220546855156625615821563300950689966162812284866598542719,180786690877116401986188172019386981761,42270255077785405874425325301439874,35421207493800379325830,3179084428597937832759425867145,16554938541578173535401074942153996997344626936023664540162987076238412153116358768134912391355786,49819321750746959640498562318226617722167865507627547026890123,37484418636611283793597867869281676,127616273427145656706151628732917783949,2703769857682865580741826780559,252563705030937421494138273698468502928,181454225958018219141505961409596464539,3733681566197788195914233519516,159522937652562406013775413608962366886,30507200271690417996972085445172647,41070674533155461269568891852079945734413953279084766062441195233038435193642386027567200892135497433535438790397750562364841,1677031144117637725396971433747280679771562,45367538330292077327906161850966502330591657411074161681943825650329625384247378747050229734020326552317022787513454398905776,233962301564946960096413498573700242865,25111423198109535113332885581654124277511383157483258131881396,2373971310124419751478118015423057409514934,159524722504612361883459631334130490812,1496748683559338275923789573420080080966150396565921215,9024147946090807727622075473780279607283238922298585259456,159522937652567241716315270791656644034,7552964202039888681551870985883288603421395771230087880132,44461359549411616743750903688961478,2248356640289046589891889733064,446099678294150901181554121,1113222863857305797367219334760399009913586142460217506051647899597753901688818917791509276881549063724490,18323802805700176900934991503044080561176543687245392305424482270166657786220778060136147243343307,250574081778457597195904783995239505356,25962752094406770851584319121530317,16554938541578173535423689480168923703971821831664505517933948379798241514057079584396257301470670,14318020388176185384215104365935133688061861327,135618056532608397602190885933665036627723404968607642265596575002959622606748156787567241780057447888,109371047835212254509357704456591513731412634039613084298269170947065669746149356407145126233653747153,24502874143112625009266541457874386,2069001871613459173593639282677774916885971,249914984625692740377141594861191077332,124681802908693337433826761638746218603701757900484597263403983305237896584616427127782539365250604501,43243335317791163621579481021980118,25962752089563983933305315077922263,1238660052619079359413216785341741800730623344514637389066125928076526289741115584095335228875251621830104,5709682307680152672496673525822275573690670554,1256566527356685258387429368830972399240457975901802130120934415711674950808882127883499356127986052505051,172635677703383090452663436612175616476716079175191838523955985302736591157170738392076809864923115188418834360713367793204043229,4549891071638355204385110300131858758770990558,84179766460990298781704463399482370715841156896138271285007795962802606925957719893847034414132460136573433912800,371650874001752696117355010261570497641295787914912076750885268901243184512853431753402986975506464711500277568832776416369155553,107066489577462889866352630024235140246282740528980237018570211,107069505615490646057029528997785546528875578533956164713029092,3016268536164266604342101360234427708220789828257075797477,957920064176400335405481564922562188691585974896369126,1101580559825538052688241634982946502166177450197294567,82376122453397850703898785805811667792110022733507201765229222853988015679774745081231112492795894608625518550504,24831626732744891826117665904401009727604489767942115085187978098759774738615511588329,250569294921735001846295281856107617770,14318020414759203727827894992865140775942462955,234620424716309014562779574406723247596,2009142084206554078047524597867788462300653,14318200083846341834907335207573727594965736942,4549891071638355204385111628441567045143862768,4610033531396999283203217923318701205801016277587493983805749498571566751500648974538488379250656126650733143988191206897,14604483842678171126063670352780788,38332820851608633119013824560142104573736122425428923410054531451341400772257910364533644622913690198904508882422,4415972265572616196957905085072841903035227639,25800473008111846123168991139438072,249914984625687902164655582360477867513,11061866597186511351409974675896925689316646394,5149982904610735908258527518203,152295843309078862493384623945898664298172493987789404954432709288218125510403681603916108322676448764,388070943804739122054143485,43567883625533633735190737211399679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 851595651407167749985880207216275909999052651270130279748366471587008512521171528876043957500794424296620199268986444435640747242960855324122657156989210872242106982544074526289559989428641787274101481309352482922421523941012380382767039228192009245711832160386770930381993340202456509049963578551998801444034343218229460826954165311515545538246065307886970863393160264362857860792024085075059179294395518242132456344371863409703241522015502521503137970963690512999726898986852991145531493160526648331821242881934131827097328246538213176527427180563556948695412337278974580619359419231436624599142842004578676177497077863796931705278845316060026585254643918139198987349727684580574064957204102042008934182956113234560435351279778117391932448629294058428489749140349845298833268246562815773728206743686996361174547001911027862037552577873750953747540640761126893425087721613724677539358240447443534706010483682700070232015521804720800689893177728810540163237009618621646483093216667667275447686502848423809487737186263772166054958865673195930927338618648194651183014638961509223245138956404967195006745532066656489551737560979715037550379931857784600585046373569027076836215945822607702720198227213146225306065851502456999687329855277593082494137528423312559874076186594784178491986346792140029360340863332546050478873717427595480066625849998311422732406611061725387901110433541160101191681492168846684060266910595191264746548519006686593412695279827138109376306019541733492961770928171408301493215083653252958790006054649140167982624593345837063936517669782916934965399973810228666227202832267183742605459646044514475383453866804732283691075537281367601469793294895572717428646830767807145760420881653165615844871167045388424139636023544704406911538207225087449333817700523974734762615103039727524221904711715551216120924744743706296937913277375192450776749840165075133316559773188157287371534088159427514314052288986846308366643018271678448551853504283851871295706640395351465006456592124550517378364626437086206673985119673814449726407001480165376055438979889039191531607636249896897416224604724603364697424262977587425047868288496910917348000248229276686991282710728173439459860244473839162150698317154593043418753919081561084636836310431630889190272637559599990177751147173685434265988655244417245737067705535894870275872856175105297325494106298975460652021349390156650978362661152335219702114780909066770440853427741738542776681355520816041511564613331193595011377222889473029233933553638334369505236571126960047955971223186397573510389837251179492209525896954952579785323346135563482856772421388092886330955139845935541835953634702693140334004096112146714586679003641528778222529205996547208991258813470459907044137623016600759332989232737090768734487171243207776071389872252630261280723739782451102210216017328524253382460317799952882566728179837978306371104498085352306481347580323425484093018256439950868226584447853013588280297691640068268920906466239235048534140190323742076821208959502566182639797006812815369043351006854384763877323363663048324575548368225286250294986430162036611780631290001585539812174923627694226982888615330289057456475618110742449471440562339957605409859836628219686186565971457750423519083299902110875763198726153168776110935332052251784472732733632775586508565190912935015330075831917484857024535641384074966681460522466213883884511829565914677911157297076006466184138439656640845680571491758685594566435449599356174418363053627308133897839333145682666934241997669340501419782744813066641904049642483555237485079592781791964224360127204991807232936274314212503857608558297522927773103518794571728138159713852113734496497250524277555166823450378953958100280408389524908545176368743448978687459247529223965371529274464868606641862059529164908874409249141544931873093603011791946736)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8032388858218151860399957738626563,343615579006593158382684746884321713670,204621648596380969407033901228490127378125044129288,297767842590622960051455434777733537289,9927175895586832983465805461234559337287056498492516433761026398702305299895560484663282813486670630477372939,15253321441563868827967957241459359066951017223994851725318154260994778248610631641692659614752272,14986323062073755067668581626453857501301938380251471646663974873223324010269998471912398137335318,249914984625687902164817707545795010071,666201497081014974878221144344274357737127130512555804032845658805256068921569910245649293725054719603399017961889304,134831242798593198850035110392935510854925107666469,303081428020920063711476432574995504678,314022468416395841289251218664144160652662704830558057575582987261956915645748671506767857167136325602418421875711528,1021393329428015820257787466429985260055912136067227469169894236935644280211343085412754151966971418222121,21073691125901105723597729846892141095122158659458803003682961892656067211804447121759106762259655986081755582322904066530884,1125555036029861525368843176385582271260102312611290693,850787727663722854937536428098011226918276921986850677017778658888,1764090259550610334549543560157668342603337,271844407811180109913458344279801077324,30587775312967424449863800934932046,200727544861498903604052904536343158352,28640030162088792050197058114068049,250567915232603412913353430185436880469,66263839466624786079318,127620492198068285634756176174392974936,134831242798593200716016781838597741825683110338143,310051034606002171724931949902294809575599265714929396092343353877832223875968452654273582966326063300120606181026206935607778912,271180037271510610378578591142101392993,36347989618887069809970804823989859,141577711217099496319887433757297581669,2024940593141410843438103372514095958227882747147003291724952731716880942667304097211250679398,13045727560882080513620531455540520705080953712498487402087,348932491227475346269392866984326143593,16415090826825781185439051903163766630641081964,25962752094407951443218230672662128,12683808315684608785650770646971936926119021713442645047326647480502430542246086614778253251026548,252563705030931376127170446398963359349,24015393153007870083274670648598135,1666189296538460370063398025152922038410872,33103031856013376667005104130006649,2572472061267133093269762943129038421849098285408238269041076697400559496906224226870614051829334923630783625439377202811,14318058513757038759248835857827861892312440450,14318020388172696730525442357800960131483147911,1021393329428015820257787466429986916609856492104022455676916286324914568592149065289355406517704383897225,27387855146364434054297886782736594248108908522200680935059759379595239053,31402730989598075675035752245063325087692658491169053700663477462374453992409637289609173502905475224856344949704268852600463,314022468416409279757704285485924785575689741906223711262168803732776939068354673874601961709110915315255230035238544,8367254154674305599553286469707794967370322919241141058580734790683308620616534938671036055699135602352037521,37484418624523058615119703857110674,316828263070387248778558018193190164043577342373227115693978877282843826636524793291088238403417733682491513041091610755167526548,2572472061267133079830474137512714265339485788060412263969223279283004691775024269767361535102755728978225123693841981079,3169281252668908103872988618394,271179793743935201531046476143653559963,289787362894078070596967764326000238236,159522937652567241716315264191096725149,18290428008263912969951713899666116028768609106662703521479584839378460674121753950624911277203102,27098557094836157474870455781858979,45367538330292077015947786723023822523201134452333214345604750280989399421794125389724406635325014331051088689747486016904869,24015403004543045903271312713064102,2221504870350406302625161279719902338653864,196739780002063761798353350045605306026,24015571418791378817272311907098283,180786690560200124561358153000472157870,149835186243697973835594869518394023072525480414808518558840682916880130410253066748293703850086473392,3763492480381030438511077400243,1306767374813719508593625189300690286419637,25962752060549764190503218990456503,5620408539512755027140146931054765458236448440,24015571433296865213048790492389052,1017773673175377741706563406954774033830805179914657469,196734181541973276900448600354816368319,25963197756447100751516811624718017,116933601584033242607243033996187017525720796602051,2786688632000993360155136049364506393798438453602538055155819631490991396961230533,2528847396715886527637037980354762615346986521351970766808012961806019536835392434577233142428264775628933041237073911996671236087495,21905457970150020451226354687516360,18724300374935347711839964533805029496419019991817514372303022389485582031024672357370705384611530,265862394982954168886102676221156925132,2482843722555667435136162192754301986938573,13045524001472219136027974776387593668905564941460181753550,285804709508816567281951479211538980559,22068687892321207279888501615795921,38332820851612187501582278090484768274463958064737472438833714265821421038306400755679083322111627375872607100666,38332820851612187501582278090484768274463958064737472438833714265821421038306400755679060351930506666188971548431,12775265998220678804257770508992953493184820728499219537813,172635677703380626775018918538703702353469559871911121335607270471276066437356432363997211490028221462354609936397729063281729535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 629723379078550052655816780668276316333690438785114766558229386563806166248010216869285484490638114652212138923796217735107134694375688512095718626070356729138029147496966241904090255564922080608133314200559178311041420152895618409490944310271939214301999804445366857001138485410026456950831882978032828219293131235548458046957911186865389372511508208593622111258140349611006522034468705024541841167932647958557711230003033932809955307390501747902807047295354635565299486833716810839457699939581176314333963759793119401366632989905293809529640734083053429709735291660897007827362669249266707826547909758757577972470983589580671448964112789513674957434864709872988968328154459294770758475997642423631268725462210319281692293761016791663447428750597826247798918649782299954996839703381865457033786586944681006400604628253647309415631013603193837564128485439624965681779285529028897608187172409153199177249757459630398662136065987799365006493654336047976930954804568839495908704031266227876806146396851301882858873027200685525215706735925413937894178866204688573471392234413391700433787742829460539580555992323310069029065456277966344830833808000134898871640718669031506591161443631856152285220259143843024751511187283996178085716645024797321859718039938969024751731469973491935253069166747629821204543812581921691550890476764725944227834471906498079692177483245744033010295128476778427664730828409128422357755858450913832637374454333278840478110890176172126949187719752865120233123574191799904500172043486817146448562809528864571658195408761717024557744174509275331776517425457718526903135060573180944951103697218340160961758907012419091569779190059422149140659300832214802812356297790694647914342722653503830664230290318589261242152332198530615127359461447849934337115959658644477104583080962476242489950720958787193303530080868979423501521054161417260096123118866152048348167993209048199467750323358294428062847412453334341038923151279439711358673136132094994773095512718279119111307116465239744324038746033992487907915849047392137384221442349776403953915310369341328850687390627883560133668367727615787837238620167009103598983288123541856386733702300840440834724150789962764887985512184664526373424621434585109303133790838967902960009829631965285213953530455960403103160931016416640515973925622812109811203551300350631999740772782388431162999831031860527809738998251741550230474770745933644531880342283045675012555192548340010423590232129870236596428631836438115646176548346606528813595706401854234455571925203418345505401474823509946591072958637583204797189318088459105449039906063544590174980907077821059113780627722349443980654195640681888122265469052192731806243420082634285578654585923137435719180091793792600437135146977090727647089377122616030348119389211108572579181237121749351859083940221961006658842994277039989357392245842084806700950673971100962831509520748841678168365187252256632383863683464376571879324941882304441294550909768014786246820570254834994551704376404573063290016754199957455114875875035193290329124959073215207475183913650148638358105327084729714833376651102067559939317462113830751534874323851282523394022765)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4679299420362815857126742930967378939753901130949398491068568635964528935340136810995979046866516927024570396,199442100303367860702312861103678504967733792563448783247333058272002007378809220458913822,85080734054259977307366579462151872546,30830530399281401442425111318011989,271469990403840439942180240624598348506512491148200757140688408301450770479332589870386598519970231448691253687090611451504730271,314022468416377922510727627217117251634364759062438851785773088044676576455226524455197423087970794341571946268959037,109371047835212252081095705159234686725594514566296761644795347153487918080155086573377874014706442558,18290428008263912769830417172485735156674126775972544523676396522687146879493900640105901462757695,665273915421744948293205568909697164113905568957795837665263968318352064408339106372354761330619924455751,271180036964461582246708094695778296143,2941491830929447007632860356947,2177973983284185192088931761632634967269717,5516518345920857878089835913562,33103031854804450847390472539382107,204715715884220399208252957143729348958,84776730046938696971980846140639459486599932551523,233962301564946960096503596969291161956,109371047835212254509491105991085531266978766440019843156624770200811127613708801030020282043592712549,128627131405549952104529320090909648764060173869557,74557585671487696920740090006322549043152194088163852662113830068231862227082216276710895141181440833458335228413,671427733784821434947571491189774967761958815774796843791306990079]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21884103714949301735313295791634961324480202095897109886457589008430838363142627616557537900304198149778889274642313425793357712798922836581688067606008459012621642294714720646601762128871583553535633868772649282915552225395360200542307941825229075426679363477444948884410588709064343625115633475114229413010136091560771371632090634016161133155740768785837635338632418032936511602578724560389440233358787363851439974595162436147534932701776500481681810109518435931314776463881796033085544457680735334550756553144423196138042779612090030373103153432943947289330373530506557861779279257767151135286275518291079772138426233163718237546465986715900802747247512998449022962496721178807568985262732314093797417244288402344578727516669663039887927069474475012295890802531404359472094790623563871814257257160794161400831979421330849513059902208208260858461745441820835636373232211938932969334173577198496762685790651444045829506614587183805676130272496375788283312414189052078256481595781669918698173571268288969483330686296398674182559776077287521395536672373539719895177574274694285329616560765389582614866411807516178896303431606326128991400230024017344393812006766052832418289723688470123782954165580245539851757910887101207772298570267417833435669684970632640291046403039662581156924266454669106055138773823539161840450560187054360591428518785114784157307643192577505488258540687434368207488939887417794223047379619670531777698986577800344725449327826495455869579019075726225708468387233818908426809057848719850325004310293082002380427045959551131482216221830559690981102654721586296989382126633881354461104104355697071516093737899351493903987818066080440036317130804948615874170060146451574883249009056197588308153763356570623980894453610957571626753016795934602088818416525188912891571252431876943555430216157101513815806199875559258486607513959316530233611519277240491472235163913570866059079586190261049443309220765145962367019335624834244691887803600969302804124092011730150150116915109744605746110362951814078100957464732732141842727748049335895918896172560417566675374160669477638680380117567101259920871066723394299358817443896359408935219654178422311009720141727273527648989104056225036200421952521537132864172392529927046396620614262204268261244302987467592882328797521658389932403747878898756059554672854036280735753055303282380318490166445797100443062026940660907531851102935817861485003741802977112459471873340247520758064654016310158541883595421036167300910015693826503441068848408230634478276558438427176335629723865748870479962014781762645650452812192777820383711914737228874836596981286692519114561124097637405676641624894744989005933059182882349271345618008966122657384825964217702968730449776717860643579625379370017639643010051814468265156402632934016245524614606487560002179421096465841898544004444017446269882358260839974086323940266872016)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [186099059659935638877296115249930478226,136926061724223669663737572090809459522,353595011656118440685056017081438380867,1256566527356685258387429368830972399240457975901802130120934504914655744931374694026372446721432076428100,249914984625692740377231704237133833031,29856974733472189105285956805894984,314022468416377922509726244755190617287330175068829870578241135104062508129964601722168915875311492260576513910481738,314022468416377922509726244755190617287330175068829870578240914409738114988228799742090056308551999479172171732984651,314022468416377922509726244755190617287330175068829870578240791804100861948523686289712864812091937913660786560049996,314022468416377922509726244755190617287330175068829870578240914409738114988228799742090056308552294789226731564802893,38332820851608633118863066986717604649332296761331771310820424122282484739774023405987137179638527406658598052686,314022468416377922509726244755190617287330175068829870578240914409738114988228794424934644635936653227843879300080463,4679299420362381972517464231777051348795446381998507240090387092368245119992262145131476875088333128341758800,38332820851608633118863066986717604649332296761331771310820451060680664022976611736305973805871997799627877360465,38332820851608633118863066986717604649332296761331771310820409155774030999581627230666439137343630101186978358098,172635677703364619258329147281463709119377323145546091919546673895919194422177615918664279137348788925025355063497708690275935059,38332820851608633118863066986717604649332296761331771310820424122282484739774023162627937332907331762174889665364,184143670566336260770253374672988158981755511815548582001272406562243657544701460915216369824572358313972672061124279056726074197,3228126370077052114992408691248520033529419571211598220908902436761873732721473014421312485893218855473764917159890363222,38332820851608633118863066986717604649332296761331771310820424122282484739774024136233115909758927322638916363095,38332820851608633118863066986717604649332296761331771310820424122282484739774023324936734182134297625738946388824,44045426392711579873112557075080405050104279811289400089139502934728130415757226985985166849064650124976468437095286137004889,21073691125899001374307757236506800429611489641790294423772782403895042063180604471897847070178134290437287419607397712372570,314022468416377922509726244755190617287330175068829870578240914409738114988228805724265074447990576309924814867506011,38332820851608633118863066986717604649332296761331771310820424122282484739774022513521494491455449003755852374876,314022468416377922509726244755190617287330175068829870578240914409738114988228799741846627773180965002240760381285213,38332820851608633118863066986717604649332296761331771310820421129127131486084846843740676759173233047783530931038,314022468416377922509726244755190617287330175068829870578240791804100861948572690273781768307656265743347781224997727,314022468416377922509726244755190617287330175068829870578240791804100861948518241107228131901799407627206985672401760,314022468416377922509726244755190617287330175068829870578240791804100861948507352736100659765844367730901957579219809,38332820851608633118863066986717604649332296761331771310820451060680664022976610843840333535835706531160418001762,38332820851608633118863066986717604649332296761331771310820424122282484739774023162598221934195132812010539033443,26444811223671210926017811998707876114673005127365412625685728760547076224090437403384065585654942327720515890361515697611620,249133487642390631251174167168603884356732066495923385838098460549607238225370910739917612365760035699179586284648336686535779173,314022468416377922509726244755190617287330175068829870578240791804100861948523685625098866917214821620925893695349606,3712378258144715894031139719018397992204607523917010215492523618781674474547588234143572311512644575995202624435435709287,38332820851608633118863066986717604649332296761331771310820451060680664022976611655196147268335192559082818085736,14538282990861417237634706073405411806071205754899154179613558407167343662310564660879664383550011688915839585915206811627257269149868905,360820133009093262320538067559058678170454260214082765530230808041292844365883203469190454160430389413714736952722277182933672810,184143670566336260770253374672988158981755511815548582001272406562243657544701460549840960491846628763051463882053524142742938475,314022468416377922509726244755190617287330175068829870578240914409738114988228799742090056308550671277570066820997996,314022468416377922509726244755190617287330175068829870578240889889809461134007066008537621903605061579346216795349869,38332820851608633118863066986717604649332296761331771310820421129127131486084846924860411653465469551992864088942,2955838529610492004929847849443808691572361299673766015223650779406867819150013497063805633627774213290224398437588048166637952672623,38332820851608633118863066986717604649332296761331771310820415142816424978706493962577240367884504083492361053040,139936761875812416642007643895747676635264433481180632925798601580439069878726140473120516814723673589672524308018867383406672144856260911985,314022468416377922509726244755190617287330175068829870578240914409738114988228808382721095733219410804832437450941298,314022468416377922509726244755190617287330175068829870578240914409738114988228799742008926670137392797476382727840627,38332820851608633118863066986717604649332296761331771310820451060680664022976610843840331117984067301902068589428,314022468416377922509726244755190617287330175068829870578240914409738114988228797748248062631176861921859477205787509,2896563935180319389331789792725976390640503,467949931758845973482910686759010889414890438869294141683879378524981128131208982342697897804683261444680655376065410,4679299420362381972517464231777051348795446381998507240090387092368245119992262145131476875088333128073323399,2341300879343272075559443289185064362353544,11061953714124984485838418210935514998250152843,377173020162301757471193026542902713986423948440839052,233962301564917945138890893369176204174,244588337056218254407436643335656612751,29856974740725743986936139547648912,17082750878477312551010378456536783148380010313216774163160437073263016044602247870875272939791495029272769853179321547155143645441663897,172635677703364619258329147281463709119383788529766861682662703546051159934052828949250717204088095594107748436096441044969825235,39575910593701235851972043531902208795241145061398396958699266787774151152641283641610793873026107170387377949260472224733025325161996851752379314662067048425554386792370274031420242560089712633708613877471418642204467613522405569984460156196356203519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1726526462392893139357760500894613891239449297139841479013835255498841261633566735200987620928767132980818475159680302376116586821740754007543772992555343025330820928709658405692863729728195940812914195424134610821457024781228020561529747155313169247986374998626549072380477853310631451354870750148208456080504777917941803146029262480520631207264026326809729724883633832139975379732398148352670700928683967437147414836263279320004074940797660588223090925956120635200997708042771920741975404495738668234592081121327201838535088293291654095590960206787661495278059969589611010044570443975474330969655443880050675079688577832957200820082643714477387232793386995652607221175075349219726525186084232797734289664276000296809816878068568711458874089291271362914552186215152875955077295603781043293379180328440833332861003266909340804615077789645203596815884477797239333837192788502421282774627216198675051814287855556407584938656833981512688219163120689668768958956595277080106445516405237413241940291690586634173131496081986831809708013096592885085364957802761340634771486621149119794319689598874823748401989269582080734580626600610035545779146250824725738577395758510277615401102623668721532775217581170754645201555280805958563554221658414879466293628234765245236561765894015594131835177233990758763866771260809336573557874937523080500874064754745649449848698675433212500556700350451621554659478880165358507622121906709365621712233453381755972887341368759748588964816239964540335549500779859397294470888480456160330984564205081069352536865561572659898677700495677643481475419870360499469790697900349888090172668384729712488875401911074816308407104524700317330319330832066379593078088656020456584749665339414425142145900531690870082893477004331767293213735889711701027391983696484504689387552988360455186486081246455340410259347872879963198062203312914210148339438932904759274746281969614563287033594824008299745485977928207800572287787037056531448004993890085787721438410265818575782321958279328044055918277072815150838145134517808092791960861381985505428910700191199538553002483337509781207966529100727420295026541169830227344880820286063942670375021591711478278959969602668191308288067211226821896789273078887461638521220540416324060581148096313930918404745774975401506321877614985093315765263458994371000015767447994986750079051091280396372562113277083307375624461318213324919604535819971045193756745721392595928002622159790496357550856345689624472220003507152076535352223961710673852129576206368219160567308037337710858266617832548660140208725000134492622915897194985714396337186957522970549034034288650669016665422219588450283858892524326631315826591681559201635049028345482788548604289425937865697845150334626894823776899670598651826880737204036988604064022239981572697987927060872118658721006853798962927772708538900758622872625543961010733359520317315820548931256348043278585855804891873328035122738530201936487688831042687943583144913993786214615464000983077969950730650236)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38332820851608633118903812680265904761671026629902590485542045353559022090842813225618308336393397636519684056199,2955838529610492004929847849443808691572361299673766015223650779406867819150013497063805856646117893037286514197760217542969761309833,2221484930307549910572277408984452691403915,11061953714125309053920558540877558070272074900,348932166708926524136348511668171515030,22124778550444591208909806031404287723499332776,31072203005202951118681219154937273393471837908115381160678270329878446434770355277129442666039858096859178800108096228271295,38332820851608633118863066986717604649333732365016760664269735672440453588795731044000992959287151518244921255412,15659832777078005272803628821259765,187012965417027779153020774929169154525726455432870068647185373217273702604071005168608767]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 933535785006357210182957739487595694354313003126047643555602860833173376011541580141432827716778906508157154577137686560048230090481997473912614587567519062751194843817745295350352066433340785979815819849948756638968307999335247279576874225319942686459668163651023769901817626128500433056168137803126156398761601433043441063848333312324316162733359791510071738472426717138890913256125458978646865618928684642423397592254935012692680909278562916681195829460478795183280137958177066029849610858141752390253228098481909851284772658245971254671463942928994669460863543623509512613033973363934947348312878957564178568422629731299364111622880967120560135923726106740512676688049278317938314088142902985753031187019353335590401737779633126265471407506598826656522833257782418534451638610898371286489169643367846464893972907051259882402100239605753809355151943840824298817012363111218858240035512387232855067236555685321896755001367651860082973698455350060792992060961870277151818237467145663531499492524192145950941208676801846330419591930846719175136562836852822231121115842444221591660373941450935254339954246882465814467254030265053541047899593801383977357738198531177596275547724482791847093271220583340822728683427434940172146067297467793001221258513499540279904230791087889304231515950798687872545175771124110260878093984715942252788496878589282798623945338803113554707803623867854674948050192882317617335356170373917503099631102940700487429968394950954528082814043845057391571457083782633670853782141102733528025565169537032313103289941559085186179766032925356778015154151152148940244092597173008566402759214419949204934241588070753186507835816535965601918275446742994328341603869146060486907030095064170048719052360605417106014609291872146087331565853365238498268497488446419885014309914443801236163761020661741281971226664936840157142527631470446765632426799271111194001610021971363071392521016199132227637679461498540710146199155892390506553117659784731371391363523039100140278588380041585992305772786006154564208879300666587153006685643762558297460959168248217005705338253328499262206780803507633462868956184211807917838873103400245539315075919476224870207552791696649899071877787000496626418201384902298282417622381167832387047522527650990699509752150285631461479151128084175814495866528667560159117264855395333171432054708837856058562144630631202337242811276440441902080303476358202654701814269190532733009709841567266847656276457159108104564392387310309511473626612460948668427105062097697460603456678033281051126769444678885922962442270696908118439889334681217932997664218715804948120094469224704023095184070861089200381257478948779932183972573820090573385910629631613184328727664683110366460731996404934125393050309592971606495410426148231820233984197945133327012554137834615341544)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [571203542524704830629573270480597088476028030589472661380018825342135258627224576112761441858740723754659,40242826342709977006577748664559269,212690516020800142246590349681066223271,38332820851608633118863066986717604649332296761331771310820421129127131486084846924860411653465631701373343082154,44045426392711579873112557075080405050104279811289400089139502936535935715548591045969870215264470698066328219782735825315504,980516218044207988565208049329,2572472061266967941199677397034521536817808794163854299776951378649874430809310442603985261450432157559674922360901838518,40242836246231619959596417774167735,8238818232178861574536698229195576888429737447730893348618750457158438328957766210961585497074192030552401697,8238818232178861574536698229195576888429737470768559826448005172058214513306937208200516523788288929717921695,67494490637706816852439220202194591059913933661284142998074140051549509353381648312581715959399049884537857353690,20398952558076018989141668330025803836368499021359128197415505870140725944827483957971233807235176337341288203306574323243725901543876607]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 384879661063335893802582037882613300558274125260236753270756547928307741198631653387057431560635532248858404767137293378552737881927061511326318421678821248752607159627114005891571709193026100093618600521598995885205131283845687948500262162955685674539762566569450097331734382627415893047011489382770778126430073214479460227953414943259759699946015019386639027436802082836590784398690306629855655676499354123906085277197325193465627812798290242931186526462224862357344078099484041861063158467522580015723545664087872191667822723442174852016670330173466270025275767318942511791747113852360165405666115727708935702803379630625590453830511620475614390988688089518508709500585630934475501091757533189255338628142420937361491651755649469798023328344256879437986680188349044560605165055768261583182360808318168351502602295564745590483444536782845498957681826859340616332787368213435090664584345007933254549604347494961838140811258741751788523638079964359102099386157293876997993629698866640468659866151507879696702902973426921962406516367452085906266308724993469390579819843112483116588578199572707285408979723730193118410952064118049113622365925029329799148019816607062328942407230892470765339413343946553929314127589964872077830651989955127799070585106096846993015812294086711779585093361545319095576029961064061058988330254253422783629027314271569445786514255339014740420788518535062589902056374601368155318447782833605001135629588051219645006417612424949132221922374261048283806749597408791476398544531760388830758600946964798779331480067611985952804002658754938445314060273745975788282228559995255132951529240978240398468040936231620585647711147217078875061074221939283485556008946805744261945925638918700534942119010851378647795883678182518970673475370108028974151163222505533445118187320299108591537522597520735544334652151659821268473761142444428597610577672506607601143281592090224778773235317465751044232418016914603832061807369291890699254096317141324114457056839713335282931757717797837026531021536730481674006061833896288152852095453568137211257764180197743970300097133881362224315936005693126576582546998257178081242061043413562069519382626526431120593816346197905202636940426271141994083463468896482654371166660381097827685627489640974963355263872401085584273422778166712896783023417027557724099083754715102322950666246339711218035617446586047189284083487960448726858711402202430509748095190212114498255407966187038282577089443699874888215029081452681684245020260334228701227246401478373687658973638539944657278038970291458574454639429525030706714658477831757174975906479535333494735254851202638879789786796461040059840597147286453567214454952593827717142672932068402878669885260048905445706027268430109789650274724220678181037057483474487486188263380)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [7846895031882913633248852929735000331746253367525679147170,1005715116232771188297936795556100694388395684537462566970062311664848428827723570070248140307904206055764,895967623866058769047728880760774035003752384533634581069891996912586496088629228194772148203696649513302,38332820851608633118863066986717604649332296761331771310820424122282484739774023405987137178015051787590455896413,20398420205494747792688629274502448364297439225440656040633073138061247922724835417697079729929730434919934812889424785666657349441530215,8238818232178861631575200025389053525886167219387288765080969377869244539448224697769339620912653017561540981,3327632183597052388277220860343067426868607436008541102824016320022426565817444743,552897732264011647541333387517037644189072091065536720255228166738397845865854440297728055985202094043434289924778379,8238818232178861574536699989813385499610331011406015373057012011409618859388860888312674002896153643885636007,12776226854801488610119259801968285851287942880127812217283,67492398958009234018604631893995221033732382491429814651816229051425153891323135031377404083305490164239617337849,67492398958009234018604631893995221033732382491438042777278167451761283300408439797968328270357992573217536059903]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 564415952760814488134596006800809982584827118136940432857793722345814716657017681655120084171007698378079278151629522152244735184121531032307879486919836668772829824279646441253384467727056871580604268212092345706936700531148279066607976174185233377721141009434477606847599690581940342716656861017103106185133768364143416391986969637583018733308687290998054761514843230260174845673851256092519408822908558387663590942365323401029113125724536553521567638031714140244007439450265578062613288730744471836432634433021858459117381830991143856692882762954595225091792204889648602636440844744103786676480526111964001932240961303704400836877087107295777894845182880597929083308739452728173202237191144120563666309722343047510426430111170042352846006398279298237628045861852707536096926997081322602242937023209847804994320760384682556094990112972201955136086948983518873060050216742093145489207695457744897824306648568758216116416919759492081618831211337303324122919004507273030467005761221998872777165552166213693023403812822549099871153202450832900692317207895001038698673821202743928846029238942581981068602362375348946058823577547124680353655395615250905633503630033959905811969691628825014679415983723153870173765457289221005728612630691954072857165131496618211075877166861816311833433308809100419091162226875764341824919930059062570443727759434199110158770350931473164401862312173581937906049899161506204909799886391671793061913457987686112607292326172425838804501839509584021607028195078929339675360357440072162560172384210433281333683089475922927647514648584709835341155597094628116039123527734488850644497381894816824560556325648014703840393125003510237022781355319518816496938399241727032987701178388588375636066108480893944069872652395204576304387839833009495227239245437739209445136461508742253048505938889816293840520111959315469310960057355042508978030709421216058690841019920263686841326404766985686533353543939653094360162052589111965377482944292690911619838198137420368845763582357912777231078161521565396106041790901581228773857838727228018515348502652809297594575233055297610815226281316898876812962744387593162024746114035966899833724860299293000894830590922331676504589329924526476150810032998290990923732497955806050550834714631797212427587824785352335769659743134510711651164629918383201830620742164683415947091255520143371640214611750950380614702196629303146488639363488297234294635954580341417822548269942743013855107619483507530897764744264754466433019141414483554798280739192541002590233804679458425743420316602537888005243023970680139744355237712083200621660002991396010794456563885579856799332800637106187126747598693660401958970687718319479558053910523077697025189384874815326794054485549371600009952183684233980012894359599842726165834977869093110659101702524374032)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [676029001627744388790558452994094152191027273104396763058550648098300122602857277802515742131077296590872321980475932,10073959807010197560208897937877374826636408321456640654506490507119438574331130132767097809194219029859674654,24345959509688459558387800427695130000943888058179080204875024996325048667314209467025,4679299420362381972517464231777051348795621626588960042025114217827203807226447075043529896881495834231941778,1782773906576925186282236258963,492563410275782598786606966175554728502840999960791686502642352441082560258215554232359811971000182022213792514026132,2743954517935756754431923846497955307092599746816584199685937263999024825682238588272038245355388863396861357164788296341,60127369418430493483202627456455765566209341387852406574467175057115973173485749412213245367582517724562751335062,334955385490204681937490703918207434947827117531321313438224763671755960166288890169926543622483992113874674972207767,60127369418430493015943232678403673992555924453967810544725574628331323160220456111054888280566288403138022058648,60127369418430493015943232678403673992555924453967810544725574628331323160220456111054888280566288403138022058649,203386568948766180408340216904882956954,334955385490204681937490703918207434947827117531321313438224763671761075511315085928065244347602672182466612312517276,18290428008263912769834940300971567820557860017574446395076914881463148464026691951981210569386653,22478475410929719332306320150511249875702577125921457763827198066680011371988898515124539300117946937708110203480329246845598,4035079456979211049259884266910145828654228993784456493838179686505229118420413936886209606190405486719855997942134581919,33055370911573696915536971914527914628335443917082267818432179210608641354001888723419768138461352120758511944162355630418592,22478475410929719332306320150511249875702577125921457763827198066680011371988898515124539300117946931662152867776282247670433,22478475410929719332306320150511249875702577125921457763827198066680011371987436834950576385890516381858689924442396096047778,22478475410929719332306320150511249875702577125921457763827198066680011371988898648950804513682874169366091563928621273950883,22478475410929719332306320150511249875702577125921457763827198066680011371988898648950804513682874169365353532022892167015076,492563410275782598786606937657051242041587979959589517531164024911035644041913774512203080636213242478082521919761062,60127369418430493015943229694464262944529782709910828772343574581620520985413170069267125446894682834378065816231,3238213283663329101670752893175245017772900749828704773096849797897188891498616810019028358113665841310895668099851332264,22478475410929719332306320150511249875702577125921457763827198066680011371988533139715206574388396016499931258839398164310697,252563705030937420756178438757539031722,2743954517935756754431923846497955307092599746816584199685937263999024825682060160515763167482882258657714201343629044395,33055370911573696915536971641722348903810813733110616050618030968917451682515312886589699129855514211055875922408573040175788,492563410275782598786606937657051242041587979959589527404191368838271896971728869856306110532628436279561702011415213,289791419692917496797961727574533384878,22478475410929719332306320150511249875702577125921457763827198066680011371988533139715206574388396010455006886751488083864239,22478475410929719332306320150511249875702577125921457763827198066680133977624690053126998269601117958248617194961457429719728,562748233813110264062892812899643730535020533762998779274601458863391233100303308551212549288677780433760789073078961,2700778631646068262806372788549106166835890,413071463209325571228008657693760857269184382082194313080043842227,44045426392711579873112557075080405050104279907631132542988865012507500311072094492595377027712061309837257747352063423130292,3479275619725248328994404160306048305324993205,46359122283477449969444267489054583096180098998893509251205395600170830607368435955317883703836486231282358725568418801625782,21073691125899001374307757236506800429612278873262556357746912052956937865730105902018105328083535447858825186351098464676538,2955838529610492004929847849443808691572361306139150235993413895638724137355694883498732163981452953358141477056176011362714798631612,360820133009093262320538067559058678170454260214082765530230808033064919329835631965796569799990595290438564191181913001558125245,308697191981919742143193112836274699919473120189053375015989207453724306134494279248798788982932410268721387405372239326340033214,148868156119956834113077765634853691576311492272270483179461161922235349222610068636007975714767188864101311411786824381366912513570978769599,2085296738095375067262009088932712786667481727687594502338920541169801762252724991338244722992117068822937629155795921851845936523968,1861977715034651956539057132168582631652439513974385367354371978620058074783164904704020589250,1263271719916741504847717972698755879938755,184143670566336260770253374672988158981755511815548582001272406562243657544701459453536288420456262278949437241608026922051283652,360820133009093262320538067559058678170454260214082765530230808033064919329835631965662776220493852382289752870988915549271075525,103855923787075543815617239758058001155006723928314101265148614,225985960004859884006881134602816727751,4242378718261277087365491013761560238079828666017984391880,8656052683306421775560640672904329952097524516780679211722,68544546035091911771978892298347662661587247963741045438566067581224724619708714129585904352966839214380777843405,37159741609703309695206128017845000,122767958524508201696525487738781823045458457585139473507087684520095684534384218250609643436162263902,117291216067222273557736195152925538192867932416925,314022468416389121234438491784785533101297352440342519488619080725879186255400316908394987267402412971431443489205194,26527443219769992092633476497036489832979069492557219970897788813323093118305870589747234445086220519766183460398744647871443,217312814856355775222853439463722924711764537283028746001594685958742778825179651535016338455720354208638031529071252330736888815,1111001164067118868447701174782784367701834790602837177593377159470565301630698862772697816096471668337649,2750705649382704696477009724109394553675653926487474633565897038692122070576652176495057306870494888848042459977837985215082745932788,427425235276338132743648265392454658119120512627803842815489814353678271840701187488417964789437331198467562971924499855229641870451088496620325618172668927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 96723256983093328296584985984601554740707833171757691798197794392540021268386164146070499253764718324088930083858484610794784045120646962050654567820870422499253196047003306091965623558986382189381739272676537798965859546730096940549640561221683896926137427518778840110474206358771978901431840298342992209771970498787759984135642821884716542682872218035258359381105572018234857996760837832430851667415051085876630485036430465538496231849336179847674817015638807042819763991165794257163643912666615150504606954904110377981042923101226143781894073085770365852793222270208520785382681187450056668851115004809722721472597964886186496966090245829081452144909402345484766811698474945278463461779691765700675130253483580141770338398127896287648394484557809437281007530075284392874177903663087156396810903685911847711531808425454549413317761004903159047726568554169776272589044924474643482251259764918575109890930511833966456343961241565006463890512387608162672449499354230668298820169714425737978779345969436018688374234169476196573210181199642144319461131796360497499796197832426850501178193970594868328066066766796540111536233080408703796391027389036451932341759264971511751320607889974680775637131688300489544166350810570128968533752502507711663945776691283857204769682604865253412149724406491788182173188290622351165646095923268902750788064754302232406809648557106012651480225632130557545722387470600104735637326058078434764121272764607628776145967207379146399434050803064264609252634726394155985983755240047043531467777649612706526195247107217277281557667907461798341357512117720966972574919327575820729467039600648051498078553455574579144092418950874700959759782716144440181455257588165742494809345985809439844650458980419360640746532183012396536847742246733042519052327818697139672677275722560235912203615734728840581489352732388283587828374521343286068173392768242030780468928738656921855539420484310127949822396025333903120930452773664212506658999160606004556105165418554065951267356497003473286204199950198645711084859898267448366023604716846106831209752360567152220137669977521276130714353077783509929737891103560580774267289801552609327843655933713974245490377918696878706713384705634773597032604994316504906332405773078915829835417053985088179386847810735636449042541212571450304495881541550960054773033277231091342094458792223625288413699342802426041502185651126534087085712841498406502789093573058527472493035550488277592941547919903979204347824624939187794147556971357918620624138963217216058466344061064301711287422323775014014642325839761019399560839646535939990229134731499652874906783450195343971085787613522078512163792584823471382012921811741540716898780013057717477477578991838036625059373411053076935713183361786320772082952918516246727856074830424203803626611730870884219626261330108752287974619038098215097380527739313812259801154421138736451381815366825622036339997278171221626074131854300609857425210671541222033153566591414559457320776926283991953194614065255199000763976118467542209892942888536152864559727772347472151380)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [213352858537415744389747911811858345048,395289707478433728231293077780181276583606048563074313122174047594871690856764747316775922621297099769396443859758273,3238213283663329112870297423954649637814827818915676265978733986001354140418197093475004204722439028291770441941326605607,13350957987696808115359081041228384301122313465497187343890294633496047572870054664523459982372136,2528945550636690763660645814830340944141066968297080784666564263318767053118288778220737511929975377093085332104245707743567154359593,3238213283663329101670752125514156798663519984464837375255897199701706170409543008003320833817731378370076924412443077932,82525878739027538413231290912444981768373804040964986559385534061773762604541639474304888358239894211338441600388,48253138119925992682993413560181702926372661135189799303624270093094001648770338151269657313519301209569108274608,199442100303367860702717276761342734704270139814990874579324947689362999142574292349529521,898207368608236584698542197829288225793627411907624282097806825637797489506475183351412842939799676693939,233962301564946960096503588171320634804,612010661875871681258091449565297538498129675888048994405370137835912120863657827608085131599639457678501474079976899,48253138119925992682993413560181702932706476645998823274263027142109543194795795361903483657425130176337844219391]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1384037409427436374999937701565191552631418534419167759685448110010994491088669168197662708704859591905829375249703173282898648958750320571722114066367311492069155255010125416434551995150125130379450001222000042066688576409475329866451686404095604209432008867045639226344335851632026442625850691847520047548607149747864674217188094328147803848600626300723269481174077630466639099149535565007348707867882462392818474800741636816874745970301791905378120974905911430191488062237617076932694051408267405918704376566393358189736339305339685487129892106507488077228094976004353790785131339842861135860408527722884923340472036281909269126025651631960551705840740652249826763906278522513283701283441863322226977327921732578512568257654537539502381068680901992690143560705629509862961599709772204655548966890480721032407757876455801757673470455010444458482869375902979334876005655798183434076824494411860061354216153996651456316993099472594148984208140177053943523995219631116374524409836780810028123296689936409287374776168155970339225134152639724681479299480957143692843189183648107021898744323268039179773227363220108166975049375528853104144271983410586382540309536662631135993410341148661263496539409760582867151931161921717909474056514075866775987072198359591755310945532490253342159357360163828943887053479619322284693788754261896633644852572406886173955193917932886385613885968884521369506709856219137368390113289961211214808843637773846670244180345885543019165463453926918878680918706159238806917604689609165351259939735123824005574620875029498697683902645609264147094244573379104117862215464148953982478788261107065235359499983343382674962546811957836248937669382856500286559395054463906409454668048204772720860157388303143904841230143183365787082996113684086188217828645824177469941758595257635032117908095761515530810673720918359305878883238444680501009501705550699427531552429816551794451161558689783943439443553643419701003898782757001793601145113010219584260374725366699771266185637164161674484270343278578428224065642789323214473843106078661276790700928559595053252670693962946004294067562276064314306794264993569208158002491652572337506336249236732427708731213658115578231616100161161392342950326098701203014981440165005235886943400329977266758394770689390835667316127992521710577255050260811618608891701057095773943536112008317487293750970273384970206228854444653519712895439826802662240511932353187516324678789115405302770024991804322164571235385994350009889226121744439063018919599531258498263389740952874063501748197076436434960819240266465451322568723240005143572197457582569668066851437895393768985803701591958081142521995838748532406074039702737398986168317714805694391183746363077877363193084153462597198004496319447931256413062855716613611645703262766396155677432612330416967779485176)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [244588337076025294740980892557662138082,169714663021082793868608860402690544897373025755329025225446461301096959277966156355200009355070259783986046804411772613300628498076867342133,87771946927980010906565452104899881199807746690848074524275354817536436547194203479033432603793403702,38483200975586845987713772536292859736714115438578079130679131403523987987786475935071259562998799929016766803767,315254382392007442331351224617311349796776277201687632064125449561299333941227303147733747375355059269113711951982392,4679299420362381972522438071380821603040878125283314037571454371321035703317587697667287068398041399264653113,38332820851608633118903815167550049707261537519429291507107707269317166800041304098532905938197785599970627399482,38332820851608633118903816162135799302565345420254540399075071392344687962458322417429543536141685853244121788219,38332820851608633118903815167550049704546224797286401455670689721214567140559895276000314727833832524468055027516,38483200975586845987713772535867878678126223759439196075705826731955033703181062325406911676604448471874487299901,4679299420362849231924179255895820148647790662967150493210016671613553181916374272615238731978245010291273534,4679299420362381972522438374937656496107724762930677318179075206028042759579834685143120102592473781351067455,4679299420362381972522438071380818887728155982393262600553906268721376221908765165076076704444965896692281152,4679299420362381972522438071380820698415180958750537290923133990946755599645832497350380510135666337443327809,22478475410929719332306320150511249875702577125921457763827198066680011371987436834945131868019781366443275894685894424244036,233962301564951799341646976434752728901,314022468416377922509726244755190617287330175068829870578240914409738114988228799742008926670136064469751498553798470,493794722969419925441404513094752655454911152557103004937865489720867151763565682076687698181855689694531619179835211,38332820851608633118863066986717604649332296761331771310820409155774030999581627717553215603029021317387941687119,38332820851608633118863066986717604649332296761331771310820451062507630386958569546163197738685430832100752338769,55467860934207207891810496211848304760081471495240397935768005179240101729143204103062005304815286466805766401882,571203542524704830629573270480597088476006638427552153331345456179591489223175396489285454477883462496146,4679299420362381972517464413998603536552632135402108818575830145294490748229359867880155131979762663816277908,571203542524704830629573270480597088476006638427552153331345456179589495056593814217890901226955535921051,60127369418430493015943229695071398848206301362228710378027208132128991387570093876631006501935725968586772164595,4679299420362381972517464231777051348795446381998507240090387092591263474970528509066422907976367207190999037,8511596061658290806709085514957107260011734124949768178604043314611168100873571390705618733084671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2705178617283312328934839747115694159905893236209045117343493319695004080472501420564181706717621397459594865124563857539385972742626208067620224879250169513477241614095292939781232021593034861030351101186816325093033455962483821841936581956428029521561540970977033387109595108769136028923742147940683494593752312032199192372197859701544501803323164331126695578216282132592392479387108208962465567639339562990981908499081129190733383313806921450861149358472505408330668398911514217248728770123226250636679713795261639885694528224088587399432954998297645668497954884206322555893210707389505957296263888749265250430823957105518746627319604194206834082979421645490623813072485599957461349525185178807516282129094944789529634818109172190597072102552129380893855479108917157146437607442102018822969006678736664669257585310613625591011409252425570431659578941980055419829364797712703938716190392062996453177884823938719515437073740467197374232337625219172710638477160420054921081570696763896806381877192966870718650553477082822127272520535440553885716777659461315334586006220002175713938442149494713915155090753003702553611297268986996565430632006473313206014229629498896317489565367954865595001136114095213452294274373130561959361935896259079827727598927872579101678982268941918621151258804732063755764634043830151185031771236690657486049181790325371705442248427449214072584565984297318806397222661580542657020565647034344811134366637136786586547468738839300496884597786390884001803155307057482148656430773878139872019074403596508946384809377859871409718871687013164891862698259555955198984780505331017862960044429526059124321690758519596685669771284395353736967658281675255244902165234349112602102696990229013365708328577310347889908000023447082189478721513511302362322948738055504273550113729326390900623550761452752847052267187559173349413408295738493819573086835754220106038083965102059925690609909917910860381813232836701919513037320204335625879858172278796899838451749189439223703100726077855202225939020715241781639158995417830071329160482806449194062495700873961520578452131559490165546633377790058507715217662143727250531910693297613872381157592631421541411376618482232348253828005161229279853098970736901139361023735288959796519217171659974607332468210397693638049308989588989000105617418561613907081384243009433652117092168476552001510802770891833658482009402562031197954746535044900367739332351255900739019198814842682824613345102495563629959424663671992938545707027658946630265659244963882082587652940160019605568285211692292975753401789541951438005809306676547708538471266589838548975555467910715736266451097495459996731590129600952789725605039121864430058963055717150525684971730280919836102684091113158806012000813762367248948368729010324875690674592995329375585915255286109658803416794839877130575588105113853308286283481061661507157449460082792682412467839999155351998621416614425510254540591641826716822)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820851608633119009753472796779893519974617929003478534058602473262262084081798730488065317355618375890481185,46031479349685146376701304888809946260120033149572663262869475945943236168885538178019549598214226314104338816025864734257187,271179956003212031039557772901016678436,162271834484295779309504827572952610512028424637070407334200501598551228739985098471507265914719086378241748448423637669067790551885969207333,233962301564917945434110981501388107814,58863215814559288182033420351699170610362232525135435629356397450542526507,314022468416377922509726244755190617287330175068829870578240791804100861948572696256362464354566293087669751619104812,38332820851608633118863066986717604649332296761331771310820409155774030999581627960942128428406969235551316717613,41540920372848416818786233852276782,38332820851608633118863066986717604649332296761331771310820409155774030999581627474085069778252614723223741902897,38332820851608633118863066986717604649332296761331771310820409155774030999581627798603623436679251429989168558130,21073691125899001374307757236506800429611489641790294423772787340810448537863478505625539087327310476454404595282388212363315,38332820851608633118863066986717604649332296761331771310820409155774030999581627474085069778252614723223741902900,38332820851608633118863066986717604649332296761331771310820451060680664022976612466641097517890656793232939266101,5406899704712881237514590492626061302495108833911255559859771268916610937166712102679525014178090667439572800188698439735,5366552050367773290801216755563514241958707180898298942471792216470663318072698959013436805533088513823386813126624260152,5336291309608942330766186452766603946556405941138581479430807927136202603752189101263870649049336898611247322830068625465,5295943655263834384052812715704056886020004288125624862042828874690254984658175957597782440404334744995061335767994445882,661253249304096462914176504747521736771143706929259608667818119099154292508937133906772699563139454635575384964444219,636626995431349913406502104684931978142968869885218704500350435721500716401751377274638783153836382360071242470502461,641552246205899223308036984697449929868603837294026885333843972397031431623188528601065566435696996815172070969290814,314022468416377922509726244755190617287330175068829870578241086064205200421521134255794293046566178885952193955999807,2572472061266967941199677397034521536817808794163854299776949169134589495873624260167885501449648478303099491663850090560,21073691125899001374307757236506800429611489641792103896049974968057590424446531431985384149853996573418782417375097327300673,172635677703364619258329147281463709119377323145546091919546471681507841456258030704141545440131805314535232196108750603713359938,5376638963954050277479560189829151007092807594151538096818786979336929982392239622304001806580630358660663973942527111235,656327998529547153012641624735003785045508739520451427834324582423623577287499982580345916281278840306584143467229252,43962794396612798798243567661576308670125729225918864936728921837327845568090525031073413034124440588373643678544766655639621,571203542524704830629573270480597088476006638427552153331345456179589495056593814217890901226955535921222,4679299420362381972517464231777051348795446381998507240090381977023197143503616605305961808649680955279257671,651402747754997843111106744722485833319873772111643247000831045748092862066062831253919132999418225851483314968440904,571203542524704830629573270480597088476006638427552153331345456179589495056593814217890811150564942000201,453161404079388119574327824218638276363066333907113968452716194599886481036262679374237571828770679553024666596651083,4679299420362381972517464231777051348795446381998507240090381977023197143503616635016522751408715768833093708,4679299420362381972517464231777051348795446381998507240090381977023197143503616605305961808559589171254112333,38332820851608633118863066986717604649332296761331771310820451060680664022976612466581663097230484839171568545870,44045426392711579873112557075080405050104279811289400089139502934728130415757226985881715692284113805655675312230330657779791,204451309927572697730056212936028725558620006557811656699546537605042954170575614722296495735103808904839157384286173732586762320,5376638963954050277479560189829151007092807605912003484251570436097106971566417784728018781569280036406673336663344787537,21073691125899001374307757236506800429611489641790294423772767593349640791949323723622921719998015318091346645383908367118418,2572472061266967941199677397034521536817808794163854299776949169110063573236001431106313686523195229259197599542419763283,1414231471745962960964232374529750705105939031208374308231005853463092728736524150424947310697098065842983585879918933562179805360212,172635677703364619258329147281463709119377323145546091919546471681507841456258030704052320676613577378106563685027053076746448981,172635677703364619258329147281463709119377323145546091919546512126366164174411611662707245284356262578249654564538455212993654870,656327998529547153012641624735003785045508739520451427834324582423623577287499982580345916281279873342266669711601751,571203542524704830629573270480597088476006638427552153331345456179589495056593834770220292615596796915800,4679299420362381972517464231777051348795446381998507240090381977023197143503616694447316634211917726704840793,44045426392711579873112557075080405050104279811289400089139502933723745035380325721624980261022966169345865171178605005353050,21073691125899001374307757236506800429611489641790294423772762656433768438622026102799572233980262574857651506620340124102747,4679299420362381972517464231777051348795446381998507240090381977023197143503616674630604008630976349630214236,571203542524704830629573270480597088476006638427552153331345456179589495056593814217890811135171510775901,79967857157703836125153552823715124159436034871612473465081933381801936241955587541515797747238168244102535163998,5376638963954050277479560189829151007092807594151538096818786979557609340276927617903616094502920133483177089344714420319,38332820851608633118863066986717604649332296761331771310820409155774030999581627474075166257938313666626039427168,5295943655263834384052812715704056886020004288125624862042828874690275938207373378204906032865196755527440626487922896993,314022468416377922509726244755190617287330175068829870578241135104062508129964601722899191564602555347469713744703586,44045426392711579873112557075080405050104279811289400089139502933723745035380325587831400764280058020534544978181152718303331,254552824474533089265381968863856541341245328086864563273794011373266816681240843669219326530476795462317814336360795614369394788,38332820851608633118863066986717604649332296761331771310820409155774030999581627474085069778252560680028213456997,16815741970008914239983919107045335599935500392,157129178440825475785569295515349842825589032202345,314022468416377922509726244755190617287330175068829870578240914409738114988228799742090056308550671151447287022071914,172635677703364619258329147281463709119377323145546091919546673895919797097572850709536459093346535696107676140601043599115792491,30411147036412702519729303846904502353643433225151099941393621534001536956651537994862952605019605950861785364931579715104876,314022468416377922509726244755190617287330175068829870578240914409738114988228799742008926670136064595874278352728173,454392716773025447049711544221767764294475077194919698650443028053377631252482013721129558189404495548552017571065967,5709649632596343184590811509920316937480548464,172635677703364619258861261361375276798031800064570887192360398248821861194526332569087793016335638522889662100060316319034224783,4679299420362849231924179255903232651610373232539812529547213458464722668278485669347577133879501574230880497,38619926541107075358696231353102699,898207368608236586191179566088815369038556700670199389294862834742361837889027790530712079365202199556500,898207368608236586191179566088815369038556700670199389294862834742361838538104544570410342713833637917132,898207368608236586191179566088815369038556700670199389294862834775030276045195721368654070879600733434336,78317162274743520322658786302249061132598873489286414842980609401729794604130205122568671153678701968018200703487]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 229069626938784923187435617941238091848192789042033823066898242630847018439510915695356693811892659335239654619031010841985395419008181136762499640024416060395719936801558334915973052275596286320918392104386650480318335238512397249717305939006140182529969339228487938189427989058318732432860354205789480997785039455491320033921546535344773877666693103503086279859271357229906845511598514681435960871683620649162439231213805783340429483665545035731975036548157464606786033712543760360411515460355537423289076574578486472370896240512549165556070183712410735479804024376959554253064304949290931400395332290253355426094659199117920403001807866882949680462123944248953800403031473118377747041890356295582116827734298837579966237407366274554255368415903095928376873502975917280951973557370756004366967504452463793377007924124312704187374102512849710519796916363752797372465382223092750826047341175399745363396645953773990557275339816709582213536267659602418475559305992456031548503726937103152837826741612547232881567783129975599225941439406501797865503880592741506377232149901319502015462792776072736921332814142235280625144172888683660822148081199305666506145200411138947982169722727553293595952162784463941179792799532763343624226199848339947707868003976403335207740971941399546796641380420198390512870345663740332599643551157191458640030045521082500538971654071009713866926649920196432349020161340901905028230504640288127163936765533038875659717303331487375585090057303472233584248199565929234393082617119821655343035310187129038296777712084249110216622516677617756219691283142827735239887544267526249846435302295831690128967487443050143051662347382056551955168057945325440413894115156099398893781991177611017780386085003303645202772641108996535407765337160323913025208930875655006086289370502557781032350832760721965179931362105892125402929992467192834975290292850279195256132535409730021009418249593745509004230717815221458868800100214276336246387444139537910593654108111407909245872653993802600300825932262667035765020818087133755278976315941634547786937477086540923859932744986981652665231477190415755304545321714193068541660556217932379060757271612488060191086871924767416663245796256616457182563693860523589741169336959675186553864807112143338201660561002336699257024686869579473699139695064134889899260356475344582282324731778819386006881985409425480701607217355060084676098684862794587105802062965626364117243916592426906692673590953541288308681943486785272622236905350164140310348009676886755003511239926576626482453386655369811491600188174828491760497442369699973175352809527651783207319496096832549036838337970101323402127520076337070945247305890650854019502429585657884731880804155106879276340116733935750801067836360056026439633018901457940835353443172097164080075315073618664460191413201411390982357471577352809096298407353680278311782966593418741370997700857938156964487354004150456057875863230256867688492046242243968969815566359395567616582970867007346277231324054656272238401675021331808802617952897975130008121416238265318769469639464701422313651429270961142376770165194312)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1021393329428015820257969584227937710968074328512375573725404297302325199033161129460068098259404296663574,29856974738309073029346813793317400,61480129946108220854969095242807835313435013764450297146510416178237828284463706709111347833715930536044281311772,571203542524761869131369538073219349390451988209277723120684481896695196873462944149412630344091429876285,2572472061266967941199677397034521536817808794163854299776948566459194261082707516835110117418228332302170706685609488964,555406625929409564133794722399813252526711,94907467501919670896385979286714104022858568037650472045448041929988085587387649969948754183220397616769793011920821715579526148158572835451,1414231471745962960964232374529750705105939031208313585004925469077919404086819763020584995729776957960265072074068756557880902136445,2417940608951053943104402962076453784015149068400864955429409660743492164721023320090152043669310619893190141587706315188832668070527,2572472061266967941199677397034521536817905135896308149139027350214469954312757068106145167627252890008994629535064502912,314022468416377922510560655439775014063692488794755040274441910467209019099570277388741690190125101257291734716625537,38332820851608633118964923759555939344259079973603153288684888011038114500421589681483784938736512130942635192962,2572472061266967941199677397034521536817905135896308149139027350214469954312757068106145167627246844051658925488065327747,314022468416377922509726244755190617287341935534217303361697674586727289344818978040057495242417496214236943744086660,2572472061266967941199677397034521536817905135896308149139027350214469952851076894143230940196697040588715591601913705093,2572472061266967941199677397034521536817905135896308149139027350214469954312890894371358732554484547990355077827091608198,2572472061266967941199677397034521536817905135896308149139027350214469954312890894371358732554484547252323172097984672391,2572472061266967941199677397034521536817905135896308149139027350214469953947381658773419438076325636905677900693901521544,4679299420362849231924178648737665391868135799417884360526185891422130551773259542551008932438926945215951497,2572472061266967941199677397034521536817905135896308149139027350337075590104295070565114650798273430515986110663247377034,2572472061266967941206512889362636915209768868207185483555864709951650654266692048444029362029567306390897704467915977355,38332820851608633118863066986717604649333732365016760664269735667325108562599972905280455962209167018337054601868,4679299420362381972529400596646091738451201914821854618925757106772117286479958384193921916209605520486675086,2572472061266967941199677397034521536817882903815174584429506024585348286234449240269089364638957314152865121209289912975,4679299420362381972526416657235043712309457857840082236925710395969942479193916596431088244604036760530432657,11585384216542928576249779390362940685741603507744433811969130040423016986173938804048528588410637257146986823511140579026100030697222802,2572472061266967941199677397034521536817905135896308149139027350214469953947381658773419438076331681830049988603981968019,314022468416377922509726244755190617287341935534217303361697674586727289166391221764979622735812757067081122584834708,21073691125899001374363753589658721609398426568353263481357048507708121535306313380080305183281698706333131160453875293598357,38332820851608633118863066986717604649333732365016760664269735672440453588795731043981181080889235610274394911382,20716317873896542394054960789958268629907737701908668617366733691875641063313293119174031503950777863162028779217450425205357746646528663,4679299420362381972526416657235043712309457857842894452071929787414708608555283896398595553538533962211766936,2572472061266967941199677397034521536817905135896308149139027350214469952851076888698713069461681625174685835100241900185,4679299420362381972526417264370947388828110175721687920559260904440344636117723960312143285647170969236779675,138859427057150584934369816013521413593143224611491,571203542524704830630969637865582129357963890471408424748889338963540745814888107548686316142842349728534,2572472061267206471786185352505020903019347687044759157845010959259111651378840307326116578058003999232379133770080564070,247185130998707378349229556925773305617377583039994164121617600053745319092012424510092135,4679299420362782482329306120312423695548424334518107546614217095725654771794917933049529354515155222446322544,612000741558603363898827777965585228711153980422975980629017153400020541566825128703210699848978253276722848447181711,1113222863857305790404694025023386019738234668404725744645261788434885857522323250959273423654844788487136,4679299420362381972517464353290200654498598669168924230340864312719277029179552392617193198684804963419403233,74707121772290450128565725565059809092045740228328650996929626937571545511713896853526242921247658997166997877734,38332820851612460907922871490458954890183768468831308681430514822530093480126542172775940418594934414135921849319,2024940593141410843436888530335934919617578115639885065716631864860718049123041990618983478252,74707121772290449694681121260746553688343062935920392987489808500774242544263853059082798051918322817020184343535,1229755754684819313564101127439571499494893195550609592168660070029550791863691052890790398785806152545279]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 70956241618067536689210078950658959535839018150821034428249695733471443001676755982600995146934114691208016324419913790265765948234124431009994415934811095577936578730533700041982893046286384974912136371299715890955039770524186500545702553225316608532403907521824737528996361517725922337555027003021946754998833304976633225367617795844337041393379384441963897691313296741545544856859169586829715540128386877166245445578710370527890551595144086125073643869616352685590433104211994141539979788077053384933764295879109821440667240714190910689329195887503434835965061400833813384886415936281494540954831528741646381660267520542527256682716985422908529645330830999645173132870214143182188157377824964644813878937469499949168120462516673665880410208350323760623063233301608847220330064072080665271339996657429601695996369058305278655823789447443901347973988124578567630010502567681578447348303593461799628475942482629050091517092959198291575606439780788403694262307234053251936581930084964865172320730353298576501633575222349619992745825436531193348044710015468357968954826925029902577204785353748733417089039766390362472060304995229851701231543766945043183905752917796255275956980241423537804347531001372828326076700908219330873326752304865947318815053239567618069662149417628250722099746536827978928312541510321210839265722633326271744447366835615805812992821336452584496488394564682356683854761487492188363527236140677537373483239756955563303558458409936672469297526986633034609704619287950201976204983590729607283896051248047018098369892898546307498226935106084440391456777787896818262243041968721573009594701966727656856672909726280481329328041307081904501259312781209402994640315972469962292839062460527865999402613841767343175057219154595639777494914054074615716755018873321363078526664301837350657276528005248289890189377146075815300418289228775285700960038805700812442252866862413669940373936300823100562861833741830175975931282400120487343183069416778991286227995119228784904962109362927279370826465538183982817473880886684380004229900155622409137814472868934205719851339560033115942563476635395345067302627703099580509513175753269039463727174310675137906155292692336601412097329556581991476975544565123076779973345565680203643866327113446458198673887423400025805044068909102000755024094961173793749116160120232511408257551857258341433848495656928193553624922097174036225586230017598256822233459254091334793010433226016585792135757719490974846942437133286539913177309257394350692909991951854709276479568715705199705892965108296189287915111564697280154104235678284549125143772885394302446999481808357862397165918532585188287573330886956958953812436867265553258719930658021482184364468565383427338592290587002437796150686074807116974797753798377356676965819957291571518402214913417955595926349597788738262814468770524914713101041242334653460900995900299276865437660096925823670639475771197522288191600648416765842566667211049656143659008487881418482102533652919896937140845447695292372363360362766904812817640898950482748853673875405905382692682854932365494065)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4679299420362849231924178648737665391868135814227425376417040270816885863227570255326469665132673308563715364,32291636401603989923113502687474981,38332820851612461074809101279590760540716997097511409017451573572006999144790257021983261993443087749637935838504,38332820851612461074809101279955010957104695601142275348234335046622076147008861427017659913710869928052091106602,314022468416409280304617135892260394167863259812435317040498541674674529506576772871315264781647068772082480274584875,314022468416377922509726244755190617287341935534217303361697674586727289300217487643158547861136862667141846162060588,307606752967838851392222751110707227223207239208145309048299664247573731980591,29856974738309073029344614770062640,30830530399284352993549892046992742,38332820851612461074809101278497950000575022267084261962866855971317779997980509705776694145067227652075460605339,43962794396612798798243567661576308670125729225918864936728921837327673895664873701004044902343056689164368641051859510998440,4679299420362849231924179255895812910206582687410403107804647275697727052787570737395540325951984089014842794,69726994937097757645337571709996314106099425215317262567613999961086238951703426412329357715120960942,920766843205226191035390881485926449955033326873064608996978057483315057639975159224834691139310997491152988538938684538772947584669183281051055,2572472061266967941202138387900842209997386764307656188038482485195465046623768673892508534663413785593858345055029409249,5240135351910342150148417521961279184636778557320261810553838991852090894029746886005605974719455676315276460409519621814524632384543153642766823527443061992193129517241343725665626297223224832023538049782756863]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 84514828082963313002883207190527687296604326573956544319291544271864963513239948021745881807054441992038264867261513184876586350807952397221916461159544649958255232503038641606283333347499294148849787608662173046120506742912625885071264542238706543435015736839045220381602900927182259854559248383239172184020356466334740390310351191575082218765540391770976720886665207154227197940935486244858333969332100892516266540470521664150185940788281396510320420406264084954968313924262153821027541440759128173899530963348481723648788339635926663426917919788384374361287109799096170205693891563743443518893496314342205871956606363939519679543020477841662007232848243050294327667135977483889718502743315040504979135280989952683616281650692026380854247842889035682867967081695734453048252653441506820470446820843350681945966052894089456319200852619987085647616970932708507777841388179071488413276592620831262573793893498896550606605277971046616538412483573623474143855380949119343249768691541842253397702604452476907682039712593030921597345530598196390620573351149150407181456083821521292245137129769245620691722546773685065489403092003409054134003152079464485879979274339074704560800688754509756134803363322551133346056209105838146175346459749887778895647533479233549430855106212901247943824324554144931057899974128242859106372118839386208706054974094679978589382735278073970020504180020096731127758294560192975456887626857581314078369904795321571573776735746047773926347415030562690582023206192065922516303525289715082913513815430312324487721792060294763691446943391182256329290974262813862555537137834777415942752262211222750001933277888458415064735644605055845891170670332051824007901635168139087743660854038935979634470286618162967662364683014013981665744630033976211832919319156477641379933718927450167034355979104962970968399767526782507582685322423324148257361768718216316865826464060649275521182667839242685202408816946382407861730013858191665202565139600896397018088076211239658625703203070438948947233576498062671499227865759901611093412609472167707652086837253661365505732274189959830356233290493056544587918037018444518639269386131656078260030065076968601742268020979812788630900682416240959921365142455226528633335822250488234786150906190784852878359044898895919847760450085077984287825415831104533532784849012166117829150200394318362953818173656479661919167592903717706214105180151650350342253959357493013549753008619244558700562816180152956559914498708516289970388748187107587625582376213692452435561686945373167063791271066791361049767826286065179336994838612531327855246880530034031482847184904820642653665017481876006457340277049561456010187723853806346155257806841049523824930972495131614979238968851224086007079295739462806349647164870128726569532164914303665295280437221363100416834695267025433797870299777802144678388182087498286947463657364045706276280122408255093472890005)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [314022468416377922510026658679302027587571626502399437016416318993587041824136060789211179244213313008112191683016224,249914984625687903935831265800562193955,314022468416377922509726244755190617287330175068829870578240914409738114988228799742090056308550671151467078231373356,571203542524704830629573270480597088476029677299307084546462149535485085003866923833733016153012918400557,571203542524704830629573322367213753023531005900249898866661801220134964568701156714343461315571938866745,571203542524704830630180428628115426922902859071761370193065861185175813972080635205171713089885649876540,4679299420362849231924179741563035966638850417275879813684373936299436815822288751425090702504868298233067070,464243218322124066852781304247301780228447544158313493135913963189121076753430293953798501793791239732936502866458178,866958405571263280197525546658880964764149579188255177855029195138752141959321089081770016456764393260212177177185507135473577191107727557787558026100805263967957362612478236268871863956469298774,17315053055247636578578682665945471495468441575961521241154479242492835538638962138469680790776778283241525757279850784267039037371395023448318673049903622721529325416676963931,23498501793882338894509773027465353350150889839620990632194572588445512514120438635363538923711567358541254304356807295832636596044477813289793805691711368045033249740282771042,571203542524761869131369463957234544905778297635183761769658236183697899754567149340287075578753138669157,4679299420362849231924179255895820148647790662967150493210016671613553181916374272615238731978245010291275366,18290428008263912769825893823144019395492352336458455059411063685475658185508739563029817194559086,4679299420362849231924179255895812910206582687410403107804647275697727052787408438480451339064131130738456372,4679299420362849231924180470063870551287252012074094872503963927202001460374609220863207425879309383993767826,314022468416409279757704163249839758460385430744485928118117492891303725083114653113259549899636536221546039170152406,1219712916790355031473559159241424822613976,2572472061267224819775113473252564117377316009594621939488637355694862830367299561604324011251273688140385353409501444057,777481973775803580768781566536641750146082768543234482744180287892054627997814017432838226784858460167910882921523727851918028841129960412395519]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4376590013752899474266103511701190576256681368159063038584962314812999287516286107249624970631812716909904548250913346440395887271584425030761537632711395650010905720663330082073615875353564084609394184115450304663093659428916106241725715728556672819214445231453627946611393919305252973934005282708609067148075130203294639380174880404844217470405309177202412666895532540618712050792564340439436781210211466488287007310798655415397432276942530201662853590229075601015474856028195954853692518287925526084664305862098049785031924837020609890727178226352366179343153719717198131419338310216522781272786781829743024868388184123916189229431683258511567214654768539987994803791788202305025590480218954863956356018596448165811956198724734647261324553478411703663392541981459272593892012014940799426716771469882041954509402770241644752849644814422453880362585499138272150887010741255750153900896763756646809833386643258136618103478281701207079700848205645972242582584463790701580127027244004309064235522288410043269839126784413762494159326604314941575343404075218101427760217184487419495008520841411153346796089626518915160483220988667398589779642622408206403022976136927977604658628885984146563215469034751049884449333064304095504455060378747537662844976360281607340002099124515020514254392994317260769507568069472645133012474119524394336817121355228766979568601036653376447012833166681764978501727799585655237999215709296823676190216009896477472743434237648823415069071877791288829042418695940948298599070583141763191548075429805413147605668295376985722509063119899669801936611215587027442102549118150721492789785800271112558936533496838189837153355716271021868290485034655061226518434072619679443533627827541249542542721374070647232781155257264700252653969852164614464296341675497883380156530834014908807251941125312683780494904234973375725747336828538129374474187894232809307351645382128060494606534247055195078788452208783599728184646972408787127540094912008412620424570426558321240214108942644809426567907884529071048677784985020512769522747862147035126657297609750827662133772203995397100812286364215999615796390578637886305176010650466181701212953681536830984531955337746532963345523013283225092764614886176974771871041808804354910507180269252377054407151323711292071006277286803437586708506308830791602449723028064914734232989919864077750998806526137801629967772753744606479241449424855012267571929024724941220272613129780265524531725580603697863948043438829762951709439255965310541322563886964130892567796902200915876911579489039478697779503299527163554134798815486829635508414132630461512195700582824106033929853937063954907909772659297449103195720772895094796844878731480979354995921725645220610373428332903099148007261245470590705765782342845690278018838404584818309066001208983834027317182601048072846695045343730014883192)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [571203542524761869131369463957234544905778294822968615550266791417568538387267190296049426415685264848980,159522937652567243044913224847344318552,159521477319075780124642661062833125466,4115774765669426942686631907913304684749219894198499733937634475836294794506718014260035436675084170890897794003902773339,46299150691058162970129958988568243698694223170081136138553635324318499648688908437362909077826326720525583366238,25453227270485838027589939036892396102406370101711862448846283322862280458081112220526571612951751201874009125946971457173601,25453227270485838027589939036892396102406370101711862448846283322862280458081112220526571612951800724312021851524412251158626,3107083407041728274852287480089403821094527600306623834087681069685336969980604519107247430217010902028329183842656172131,379282642461148471051304624034351052379703076209304667247031380576817149122059537918876951176433896145116199685044324,4398208346085182607756729270636524176339791435185428065654915258248048564231996061318096642048167804482234556946172721254,3107083407041728274852287480089403821094527600306623834087681069685286085608313169841031137798274192928551318798850963559,255220408330663790129563308594585979461028745152747831010724898259796217098193285761178243506129269011943287436561591993970571368,159517745325993310243496000662713841771,38332820851608633118899738608374040535922138682102118508820023201034631509604355509806766118875606550081754478700,2572472061266967941202138387904922747455685919406330305120285737475077745268153387721919317168810100669023450223995893869,571203542524704830631637430297284723726092456707156111333448835538632187639156859497581832018198402283634,571203542524704830629573270480597088476016512459379492768629772011043580029245760685706450622709711878259,571203542524704830631637667448531174351969305276135009176039614197729986321129424385188663708016061823092,571203542524704830631637652627143751975496291059048928063987408979171949119137227334617910695135467911285,571203542524704830631151763074228291458362590025173129646387064604701883895005464962099338419580338026615,4679299420362381972533380153931101694142486324594850941730462286002789826438212989627026402823087004554737785,38332820851608633118863066986717604649333842954729509053421566652619551444514584465150696929137303066789860718714,4115774765669426942686631907913304684749219894198499733922824934820403940127323291617019282130239548100195575233765292156,561516921119472938775227178933565312829902156968718475361772739324508467271681397141353106254890768121409521036933247,4115774765669426942686631907949971332323240643751331756314193741719330371213310144128469810218618411495935635945066444930,502413911824881218589676754719592231053698291314074800541178546188073381308296485349949966933468654644050068743764099,571203542524704830631394700444516156829847244584007339304239466375826134063043174378834523556440065554565,571203542524704830629573292724438908270584977466077736642557390783018890164716754150130669955676943530119,571203542524704830631151763074228291458362592837388275865778509370831245100006508917350099729689935460488,4679299420362849252296032870910395191805265314370211068287340884685532544831485369198470351354300655690954889,676029001627744392618781189604841092931959031194283618861970664947355975342159454556670539813448219287901051220506762,379790538817814476585513022561057972220988556316902558790339063590418893311590954353303823471883940333574507504146434976789936269,1414231471745962960967990428021476195906860077124885394326526144278480721334707576446253064678909805291621095701782722926622309202063,45367538330292077071016396714256151322433355765408034392832081249309577854329142267134792602772696364745852113132455716829329,571203542524704830631637652627143751975496291059048928063987408979171949119137227334617910695135467911314,4660468099328384232276976913268299440002219425113279860868557074937030949450272964866943331534541088591114800203338725524,38332820851608633118985297103865883036203752634504899933803340168798682539712091216854724256237657009201480841366,4679299420362381972535370296794381189467576380852022460380385766658971302619015393202528301581761915335587993,502413911824881218589676754719592231053698291314074815350719562078927760703019128366104511778091445346268838881245338,571203542524761869131369463957234544905778294822968615550266791417568538387267181832978141081551457335454,502413911824881218589676758793664183722670463850966175714430310969804126485199804064880360659495388537143617761949855,4599946617810722314446661049827826194350954776098878627460784522746518631568243394620980362674602371566176538263363369120,159517745325993310243496011666420545697,314022468416407041380093979869244527449280708264523865183891059217022768027914138445300678114570475533600082729482408,1036612980814608715246817633716858047107772330311569706292746365576577666646059335460386012637922535032899517233138607275207271679755422810618037,314022468416377922510026658679800140070274160083780554824253630062880451296317524100794489988371466901344541328128184,211367616681540250388628359942037780667,291121297052634362819298826292182235324,291121297052634362819298852684756269245,13649422757125099759717561666440951554551953598,82376122453397850703898785805811667792110022733507201765229222853988015679774745081250948550743256545683758692544,314022468416377922509726244755190617287330175068829870578240865369880807279785325628601780042334502016290046502615234,91717390485000317086149681751415603615548487874755,8492095134177510598454155395799064698480682017613747092838029931295266292950809879804959561862007923804467615120876633858585007662337282263283251396,105829883492585849633487005207382930269061227928253805890506493547210954829018687632052003962007372224146994284324402726498239403211392524143986459140918363805268987612313770543276878666512581,751348865127929292200469096887553816974829238855743686,10055679010424542322253269751685988270928211609328187267322404309663824817973627989183943873678667534151497931,53062953329446802666451667583412787234262130409776030241342899123934344458309575798910744645306570135961876936908,65989331705033980752755368788141298232937887158967422809715828631247622932540380671734943932416337077449647044813,314022468416377922510760940894521436059535081406697169965776596229770992060431264635790971803233838343568521567516880,34888101785837406778305325367277779,314022468416377922509726244755190617287330175068829870578240791804100861948572694926160903005154825702456625574557909,61480129946108220955207561566275226646532689199698977695531072893751219305766905940941742832470203173916899391704,2572472061266967941199677397034522531585861457477101220964553989993553863495824430436385644870089255156770339018271471833,38332820851608633119013825057465340987142150793009691856026756482069420149278228567747326951785297514785816033499,2572472061267206471786184584803193455867296992270728666670129855750469489422118731275938019077035302659715894868640381149,38332820851608633118863066986717604649333732365016760664269735672440676607150709310424322430247248343729646450911,314022468416377922510694191299648907619460236978379371462195261713452462006363948236460927008153584451927922526238944,140912285378086956723469873871452551419,2955838529610492004929847849443808691572361306139150235993413895638732365280730943045415446310330999992903962924427150361502505089276,1414231471745962960964232374529750705105939031208313585004926352555374977823316793012522672903586515188002014097717799806874782120189,13986768879488189265502206451533021316060502177336235987224644917474829424740966589422392198506195329693182362154984248509684352151261309889769748739,4679299420362381972517464231777051348795446381998507240090381977023213479716252828233185814516750124448856351,4679299420362381972517464231777051348795635106562293617345011550710315550483727325741841674314316129568405796,777481973775798035429393365233644622615483122784054525791619627451361046794103689233201651245631930871092695589251060023724786189907721288005980,11585384216542928576218992664533329914239363956301876689933792482840545161023416234875633472995580121235715895723451746544685793834809724,1916619174420085140206772066993299278772661,21073691125900955416872424118707760790464896960678190182365920163256101552251853546775013040602113373075927827384309274229180,172635677703381858087712535707929360115491565389807142715793820022602356981451001546239064129301594023058036195813918616798214615,38332820851608633118997516335177291121639374956324831428148478167427475599807135864503499410384012581663552944628,18290428008263912969951713899666116028366850069682260641046316778319340701322011912332730468448757,5602102315901853889946635249659485764874126465091887055488075284841374536277891638757566015489642816027471723820423563890967072551475024852779425507772385573375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 256731345460844070760874542125773412179573964293809829925320682959073822414274086784968623406516848242780252092366366498792975502954507169144158304257932182437700285113963979912647368374726138114514859825314987278806944813505729431186452777141332446893837503723140224441661993854188127652915923042573043603214982333010218281190974449477811204095010071329695054518572659084897996940124535960174917630266385091643504545541728949865747392565084607119171101550557886483792013475033579493114066899428841269619482802759907521954868428786538866856354861026161547643922284166697497333581713842450561180291209192586385415156467352813188413415082979023923612924301312924258138005589264260532383390834924551624507753787920271232969811219834077442470324390000195250976923554466695917543386087903089458309169788778072766788104760915984622044973545372124802782346662146663481157982486624462784107650006762099453760981871747886161167804073275939814102371149296556861139597606212616704095582979969504115987275434880262113725458207584866541108630538868248566581316615296625056108934315111626006554410546749550967651325124483435056692006457475223320459064007609463899205781677081576938153818076442953843951838501944546543609495432014736799705035915566386185902830286380036210332078309871632843219461407267875839754123530182137159883620523207428230685513867186876559574221801611094750853434100735769481160549015595858147214508028100786320308173308597236239085822273267288672969722493361431664718258261478140996487067238527565139003610486874578084803448053414218038847411404857599432431731417349494971886577170676657357203729610162218850261597628512191528572471455295616026767275607522555370572920204742845847253681643682660276858337937464339905652091347817058057338491916865319084635124918225672874304010964170249882729185425782057142138224867479715742006701978625135945648182414150812049141343240962737280850996708727812897174783914432527856571475614968900591384561018272487650827311611048439011760399959778024486826780987543994805638666104254945635882293242675662760268508322746460160108344701459041958351697095905562463425480131043395577748622135407977429891466992283530863600700678304323755353671119359901019068075044762852763806512235016424605326051856614893537137531018327562129949161362188744298112916008480645069522271818935567026383061508110266809090728023227297542612307272480327541013355572445925932982570178409666365500378380515122842141205892024518221745438950476966853477332439804552957375966259579885707241517777332209503880114716601557558925212033301257855599518218792399315418788898577557525484244554565394545171271455504405137892271652683448088122917021399112299828616028873919839116870953666719409991642450944173734363258461578110476508528428082498950133836221416566037438865500056462099423755905128632659435865905953771042658937262111965133517628311257965246975826080363591588230073369473657077945921089878247903523951715349748406930207977855211551462845309223311578622529690197332298090132892141937026649424750938526469208296373540329778107995986060794696576509894062926600610079616819981531835005686760081677725488211654859774043253558605455239713726219155066182718842003491839845)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [90618811185931965342128576095809050537289819732510,21073691125901105723597724104758160692984034837395933792965383616615490886033340610174509638760973854673338596748120475941478,69726994937097757645211580869213511776856279104925799967205255881297789211813399645059432974158772875,571203542524704830629573270480597088476006638427552153331345456179589495056474971974119414641975602822088,314022468416407040012961985449608576155675902376676600017485315233665584285221233556695934738469675729726975777029116,1243916595484030083162226898365498556678174156668294911569926993508432970722498573569353133709160461706262517005450817331962240216459890107988991]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 23261020249637374497473741040046582369925740808503709929703280213693639553848143048046966909226297241060820402550355201918665448565776006193568517565031592453808843155817781096926429335042096932174646118203108268473814738148371470307226003155116819704607709704505939977693637765193739788324001825030254988580752808371234099107419491405493944452729761319294240247412943544936521845466343589223794017904090821536223936506152365099811276974595754569197381322702357585840069921110552581396908681565321441587642599930764657871848157291832610552761917820879372473837961538258191362064515165537693097799789137070609342020736834310612357517008743657324244731147328009734282605485897128444881440646479720464327037549438082871775633195435519375813831513349631797923221294516583830505423366627649156467843665592980309684659756798895348124625933714182062650646557499934398383407522146842126634119925150740834990195959906703994534062657796398550540816672999572066596749844357607380583073373800804054359779221655230749556611639684149335114262040013509130911031247603584111177480437079530197695129333337366882001963011101145537183784035459362706077083095470087412708527132066077488869402120333068589903208349643418388312163165279717578959481146836719800650684187465663860603604963314644420181186954508458465365180108236761074846709325264943713032955774838683346891834116768167332759191652628471288058292492259350569079842288317098229635193620565247916518980743009669192846994751946605505240548438830657333690407861909781230234443806972317712248454577504071166731995599633941851018025577516224510551876548461642927048359960793469816866922256909387404095054870976631952948807940273097224180635251266403473860591967763617062002020536333136001729182830942231049765702285178722050280764120035864865409296838818269835243088156656691398113855001148102665688664556654144325047154020198748717265175951275976269214568323778366529296766717956332734492257939141918228407541769765430753074430852147786084524730637369778560020042896579872950426846466364073517089032338732897933075420944626910508898759816005540179754678436753316295407110446484861160854709117458663339596512709306804386926316725050308575827807208138820908473061249949242748650246155665642851812384427999223668715879001608059382145460630950683387240176961243493283744117409380337367901389194422136366610825914439479627581055927920846124337364196135338834975670490346281114534701814142147894816711524964482259185876565177533553940869084334317294019707202552639561135590445857730951912977722399922120321085977738051336500480460168941401084349791915441392192821618430614540179134156161956666078649960861575438423083129425433193727147901499582190998407309864631303795880079468250822138620461834327297319743693264936787541162101409169759115487099751348)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596061657441118800241805323915011823276257925512691309235337072454319244559689966375743372742]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 455 s22 15360 (Replay.Compact.unpack 455 15360 2932130125687562780700882097488950116216716946526277541696717231493403559477533920199641749892877234728192212045836985323061944197854360547833709867182719089929759952652303606379622493964712585865084495409037630087355848789264332198485429696494421640774768295040913342427288988447727535573029310070814796816141528063464309036098134729564176553710661149719415799417270886102993921877698192601548247842025305383733666692948957745362754052887911008087891252459349807601587791901936283560532380529764233343648288467120035174902708646442530574504387548019262435927312465144888657281338642541668233868155878871886146849396321429874208140403335830924231834063778813803341568241236629216292030528567482655030169131577387058790604398450615141658385792565837109197258742667061879143176815612921139814446978192448084378453278480457163312797351878237370124132392617060653713439672866443557260681429239925098540947808032058725545997036949648338856305607130007647491508098215423396023665963739504506532791809726389574399285776490780492649594644915529581342874083053880286683424622588953184195484889082092568121286042882686918390893239953023372234065925174915425671225844604168558132958195329487637114561294489487133468872887364357337282171648303701726248423588393314122857382220517520659802243789171573082333414828983746751049718425256938896590449337824259617972298136404343547862472512913064138392516037264686894397725916654387975594949323981134038706895529544408991899658477505397240085881783070782343409376191001978433371588735702571026362516475687898839519871985207719846141108145259065031718318650936645978517979596531066810610927683037139386528366103419376094641707323933569875563078229804239743632009087954641859080642687863649386463637548198085698459393091066155531710339975968666327170945120291318793997098616739643328362048259610297554756246266851384023815521084194269208057239820083305183071883335709792566541039089061218866957483223291230012159847700759979426657865540310136061045070885541538873851972238754532729220164817924908138350514966235269850617260792991762266376584068179465086139718357479021552315527585763216837893697456535062912557272521473524791595083002193622928498057458974339587803078248753948268855022616832413282167507990791219541731207472851779986015240826442014922914753763621204912446973650201378267310144547478166664338547524978551112010980691040922634250955308749815734217315026122530493465251423170463801304)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211513440036525705644059274187109070602115039766675982647304 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15814
  rw [show get s23 15814 = 61966860498547015211513440036525705644059274187109070602115039766675982647304 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211513440036525705644059274187109070602115039766675982647304)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211513440036525705644059274187109070602115039766675982647304 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211513440036525705644059274187109070602115039766675982647304 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b64,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b64 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
