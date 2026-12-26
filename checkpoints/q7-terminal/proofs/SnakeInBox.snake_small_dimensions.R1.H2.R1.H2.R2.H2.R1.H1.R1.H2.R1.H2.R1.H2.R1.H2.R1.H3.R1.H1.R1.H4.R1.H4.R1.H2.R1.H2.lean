import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 40133315338247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4309263) (.fork (leaf 79716807745551) (leaf 79720028971023))) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)))) (.fork (.fork (leaf 4342037) (.fork (leaf 47830836387863) (leaf 47832447049751))) (.fork (leaf 688339999733990169691568619526) (.fork (leaf 4210967) (leaf 84118612484121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210975) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (leaf 4210983) (.fork (leaf 32438747504683) (leaf 58827026571307))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95110776004621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (.fork (leaf 61026049777679) (leaf 61027123585039))) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (leaf 4243765) (.fork (leaf 100613300346919) (leaf 35738356228151))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023577) (leaf 772530199529254877038446444568)) (.fork (leaf 70926620696633) (.fork (leaf 4374841) (leaf 35738222026797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 35738356244527) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 69823216705583) (leaf 69823216672815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216607263) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 35738356260897) (leaf 35738222010401)))) (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 48933972287557) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4276551)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 44535120453641) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4309323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4342095) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 66528305946709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342101) (leaf 65427317907539)) (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526426767385) (leaf 52233044189211))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 69825498701903))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482776611))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4309349)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (.fork (leaf 61030211084387) (leaf 59930565173323)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 69826572574827))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (leaf 4391285) (.fork (leaf 69827109511283) (leaf 69827109511271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440393785) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 69827243729007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590881))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 107211310260227))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311895646339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 87420906365063))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 114909770817679))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 119311441272983) (.fork (leaf 88520954929301) (leaf 84122774184073))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 84122774085657) (.fork (leaf 88520954912905) (leaf 88520954912793)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903761797273) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 121506572230805)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 88521357598865))) (.fork (leaf 88521223381137) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 92919941079177))) (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 101716168319113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390046765))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 131403384938639) (leaf 131404458745999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4571567))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133603213631667) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4424117) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 105015642841255) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 105015911276699)) (.fork (leaf 138001260044443) (.fork (leaf 103916399665325) (leaf 139100906021037))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 117111478853765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 4407759) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595473) (leaf 114912724066449))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579089) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134705007239381)))) (.fork (.fork (leaf 134704738771141) (leaf 1158785629363652716749034520660)) (.fork (leaf 4473301) (.fork (leaf 135804116164759) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4407767) (leaf 4587991)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 1168690358751333830316596461656))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053717661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 132506789404841) (leaf 136904835915945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 141303956250857) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4588009) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (.fork (leaf 1223161534422098876556561989742) (leaf 1223157303181730225354450518126))) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4489711))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4530727) (.fork (leaf 4588017) (leaf 138005152948451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 141303956283625)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 1247920940039705221736103870584) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 141304224719069) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 4456961))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489729) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1925227))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 137998977949721) (leaf 138000991215671)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080734260) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))) :=
  ⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 112159850332176) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) :=
  ⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) :=
  ⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196))))) :=
  ⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832))))) :=
  ⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606))))) :=
  ⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606))) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736))))) :=
  ⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2482187)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) :=
  ⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739))) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4169739) (.fork (leaf 4169867) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 61 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26106527760) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30938365968))) (.fork (leaf 33354285072) (.fork (leaf 34159591440) (leaf 2629779))))) :=
  ⟨⟨⟨(endpointC h 7 0 1 1 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 21 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2629667))))) :=
  ⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530787) (.fork (leaf 3530915) (leaf 3579939)))) (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4169763) (leaf 4169891))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 0 22 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (leaf 29327999022) (.fork (leaf 29462216750) (leaf 30938611758))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812))))) :=
  ⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 18322391116) (leaf 20335657036))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236))))) :=
  ⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23959535692) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25704366156) (leaf 26912325708)))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28791373900) (.fork (leaf 28925591628) (leaf 29328244812))))) :=
  ⟨⟨⟨(endpointC h 37 0 49 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 21 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462462540) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26107035726))))) :=
  ⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 29462478926)))) (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 30938923092) (.fork (leaf 34160148564) (leaf 21543698518))) (.fork (leaf 22080569430) (.fork (leaf 24764923990) (leaf 26912407638))))) :=
  ⟨⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 34160164950) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22483435632) (leaf 23691395184))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 26107314288)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392)))) (.fork (.fork (leaf 28791668848) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (leaf 29462757488) (.fork (leaf 30939152496) (leaf 31610241136))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 21 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨(endpointC h 55 0 26 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 27449557112))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30939218040)))) (.fork (.fork (leaf 31073435768) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852))))) :=
  ⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080880764) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076))))) :=
  ⟨⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462855804) (leaf 30939250812)) (.fork (leaf 33355169916) (.fork (leaf 2236662499016849) (leaf 29273573)))) (.fork (.fork (leaf 31370981) (.fork (leaf 33468389) (leaf 29666789))) (.fork (leaf 31764197) (.fork (leaf 33861605) (leaf 243030466705))))) :=
  ⟨⟨⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(Wedge.Glued.chooseC (x:=72) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩,⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 260212433041) (leaf 277394399377)) (.fork (leaf 2238861790740629) (.fork (leaf 29208041) (leaf 31305449)))) (.fork (.fork (leaf 33402857) (leaf 31796969)) (.fork (leaf 33894377) (.fork (leaf 243298836629) (leaf 260480802965))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.chooseC (x:=74) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩,⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 277662769301) (leaf 2241061082464409)) (.fork (leaf 29273581) (.fork (leaf 31370989) (leaf 33468397)))) (.fork (.fork (leaf 239809142937) (.fork (leaf 256991109273) (leaf 274173075609))) (.fork (leaf 2245459665911969) (.fork (leaf 239272239265) (leaf 256454205601))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.chooseC (x:=76) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide))⟩,⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.chooseC (x:=80) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 273636171937) (leaf 2265253291425989)) (.fork (leaf 31731481) (.fork (leaf 33828889) (leaf 33894425)))) (.fork (.fork (leaf 243299262661) (leaf 260481228997)) (.fork (leaf 2269651874873549) (.fork (leaf 29666849) (leaf 31764257))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.chooseC (x:=98) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide))⟩,⟨(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=98) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.chooseC (x:=102) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33861665) (leaf 243030761677)) (.fork (leaf 260212728013) (.fork (leaf 277394694349) (leaf 2271851166597329)))) (.fork (.fork (leaf 242761900241) (.fork (leaf 259943866577) (leaf 277125832913))) (.fork (leaf 2274050458321109) (.fork (leaf 242225062101) (leaf 259407028437))))) :=
  ⟨⟨⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.chooseC (x:=104) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.chooseC (x:=106) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4309263) (.fork (leaf 79716807745551) (leaf 79720028971023))) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)))) (.fork (.fork (leaf 4342037) (.fork (leaf 47830836387863) (leaf 47832447049751))) (.fork (leaf 688339999733990169691568619526) (.fork (leaf 4210967) (leaf 84118612484121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (leaf 4210983) (.fork (leaf 32438747504683) (leaf 58827026571307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (.fork (leaf 61026049777679) (leaf 61027123585039))) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (leaf 4243765) (.fork (leaf 100613300346919) (leaf 35738356228151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023577) (leaf 772530199529254877038446444568)) (.fork (leaf 70926620696633) (.fork (leaf 4374841) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 35738356244527) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 69823216705583) (leaf 69823216672815)))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 35738356260897) (leaf 35738222010401)))) (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 48933972287557) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4276551)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 44535120453641) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4342091) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4342095) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 66528305946709)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 65427317907539)) (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526426767385) (leaf 52233044189211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051153) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482776611))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4309349)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (.fork (leaf 61030211084387) (leaf 59930565173323)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (leaf 4391285) (.fork (leaf 69827109511283) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440393785) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 107211310260227))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 114909770817679))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253)))))) (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 119311441272983) (.fork (leaf 88520954929301) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 84122774085657) (.fork (leaf 88520954912905) (leaf 88520954912793)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761797273) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 121506572230805)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 88521357598865))) (.fork (leaf 88521223381137) (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)))))) (.fork (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 92919941079177))) (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 101716168319113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390046765))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 131403384938639) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4571567))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133603213631667) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 105015642841255) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 105015911276699)) (.fork (leaf 138001260044443) (.fork (leaf 103916399665325) (leaf 139100906021037))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 4407759) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595473) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134705007239381)))) (.fork (.fork (leaf 134704738771141) (leaf 1158785629363652716749034520660)) (.fork (leaf 4473301) (.fork (leaf 135804116164759) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4407767) (leaf 4587991)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 1168690358751333830316596461656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 141303956250857) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4588009) (leaf 131407411962059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (.fork (leaf 1223161534422098876556561989742) (leaf 1223157303181730225354450518126))) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4530727) (.fork (leaf 4588017) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 141303956283625)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 1247920940039705221736103870584) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 141304224719069) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 4456961)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489729) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 137998977949721) (leaf 138000991215671)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 112159850332176) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606))) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))))) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2482187)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739))) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4169739) (.fork (leaf 4169867) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (leaf 26106527760) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30938365968))) (.fork (leaf 33354285072) (.fork (leaf 34159591440) (leaf 2629779)))))) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530787) (.fork (leaf 3530915) (leaf 3579939)))) (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4169763) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (leaf 29327999022) (.fork (leaf 29462216750) (leaf 30938611758)))))) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 18322391116) (leaf 20335657036))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236)))))) (.fork (.fork (.fork (.fork (leaf 23959535692) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25704366156) (leaf 26912325708)))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28791373900) (.fork (leaf 28925591628) (leaf 29328244812))))) (.fork (.fork (.fork (leaf 29462462540) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26107035726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 29462478926)))) (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 30938923092) (.fork (leaf 34160148564) (leaf 21543698518))) (.fork (leaf 22080569430) (.fork (leaf 24764923990) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 34160164950) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22483435632) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 26107314288)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392)))) (.fork (.fork (leaf 28791668848) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (leaf 29462757488) (.fork (leaf 30939152496) (leaf 31610241136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 27449557112))))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30939218040)))) (.fork (.fork (leaf 31073435768) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852)))))) (.fork (.fork (.fork (.fork (leaf 22080880764) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30939250812)) (.fork (leaf 33355169916) (.fork (leaf 2236662499016849) (leaf 29273573)))) (.fork (.fork (leaf 31370981) (.fork (leaf 33468389) (leaf 29666789))) (.fork (leaf 31764197) (.fork (leaf 33861605) (leaf 243030466705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 260212433041) (leaf 277394399377)) (.fork (leaf 2238861790740629) (.fork (leaf 29208041) (leaf 31305449)))) (.fork (.fork (leaf 33402857) (leaf 31796969)) (.fork (leaf 33894377) (.fork (leaf 243298836629) (leaf 260480802965))))) (.fork (.fork (.fork (leaf 277662769301) (leaf 2241061082464409)) (.fork (leaf 29273581) (.fork (leaf 31370989) (leaf 33468397)))) (.fork (.fork (leaf 239809142937) (.fork (leaf 256991109273) (leaf 274173075609))) (.fork (leaf 2245459665911969) (.fork (leaf 239272239265) (leaf 256454205601)))))) (.fork (.fork (.fork (.fork (leaf 273636171937) (leaf 2265253291425989)) (.fork (leaf 31731481) (.fork (leaf 33828889) (leaf 33894425)))) (.fork (.fork (leaf 243299262661) (leaf 260481228997)) (.fork (leaf 2269651874873549) (.fork (leaf 29666849) (leaf 31764257))))) (.fork (.fork (.fork (leaf 33861665) (leaf 243030761677)) (.fork (leaf 260212728013) (.fork (leaf 277394694349) (leaf 2271851166597329)))) (.fork (.fork (leaf 242761900241) (.fork (leaf 259943866577) (leaf 277125832913))) (.fork (leaf 2274050458321109) (.fork (leaf 242225062101) (leaf 259407028437))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,62721974620447916003343,29856974738307892275596510602104849,249914984625692740376979467474434691095,244597423605448176702958263867608043552,1644360053834124907879560590187592116539426,43974660955555465882030788471492643,2795589178279578608743152335584827031729545696354209435687,43567507215594198805125342282715177,42512821916204311943080085215842346,4536095224758256227553485590573,32886730854116157514563312765433374896712696565809,4496476306026850073976747790386,13470597561010530488816491844017154292746227765,233962301564917945434038904101108486199,43567269502090665129625028923592762,244597423595527730689204753130610757695,3169205089899514502266808700992,139864739905,26774078166140795942281444182822981,140940972102,145237708871,3644650234838908657026756776010,36602663981582066421836,1306811905249702041557340940604628504842318,3644650234838908665822849798223,337644682622678749505226878858565652563,271179793743935201530920368754601496660,147387617365,233962301564954217193286210091148644438,139865002073,1110809266122141208188925383613398928855132,29856826167367962444069992996016221,3347527697054309484932488564831,146311647330,281811264772426257750606996552715341924,3644632100508856551023087980647,142011240552,285803329829589708031888176537700601962,1287211731688800043706501192404475069912759643485245548,26854801702185222375792807223038062,304675872088281061843701871,3644782009966909983647474389105,233962301564917945434128989302559871090,249914984615784383621548223609961156724,249914984615784381850534671952799076470,212692057929625910616795628322530791599,233962301564954213651349200758264303803,2206991148294064896001969964121238533673771585601999573183,3169281252668872079474821173475,25962752021863400093065534578921708,212692057335377215059369014069516308718,265862232723678548598829126245079847164,204715715834702797636837746145349112074,3169205088866370713557492830494,209004190203027195483829063202642501465242642108880671530757198124,43162096766047774152942870219264322,271180036964453118732863071963556090183,751328401830199965595201289394025873053751355124289872,34887626399937359663897861271523665,43242750948432238402841872903016787,144701559174,29858083935000943687662457752916386,285803329997958015855437189731939979684,30830530399284353119650688324735397,24527921658644105735507364066572478539191944563125201708564538315777487085490838049190,3038595224113414617236195261550709395453287734306880275695217884197104841114685863,2860738575044573416767061978280219101350498004034989367352482495261399522255212968,3723878398533908730527130325419,29856945013238511299349896722157997,212690516010896621932307325074059301296,25962722349988821341376621411570099,542082212467993474655846428984967900470074659780459978700116513195012839590728091419411931087515222970805,265862395022569459364472591800288678327,265862475835286759219624245176182510009,265862232723678548598829143839681810875,32454242362093741088905258800255422,2341300877963929563555027474510490168103359,25962752089563983969351706162401730,25962752089568706389893164498194884,8077654428303144494531250431586141420237096330361799272016551275245952090405553698954592564711878,271179956122054270383555546618413191623,271179956122054274810828167504234025416,233962301564954213651421275946368668106,212692057414605377573507233281307840971,25962682735907564155164629111149004,37321971159045143031472553543995854,29856945013238511299404873109770703,949370178612695979557278628535577177237091770663933298925001865057702999821143836088551772625,25962603507745050016945417319125459,289791500822561956476607493682885169620,149533594069,244597424051106590845695162835050861015,34887794776707811614253449079099865,244597423595537402833829644264231375322,25962752089563983807211123655053788,41657524977320113908159717963498964063937754141152,122047429718497046194311240301905140033911867412965,3961659608259324773984574607848,253903155380969617994779996591278756329,42594189297145527381072347183256043,35374632025900666463176820036080109,244591987919657472650655796081387278830,4127967199657761859482622838215299564896684716215759700200306294644000813034672623,44542568424457712653901311507501553,200727545010123037155373195676716569074,1644360053834124851059899494347431228150259,212692057454248473050364196373801210357,41945152189828673927506035142103542,27099339509208760423651869536489976,372204367044940739490769006057225261563,38133366589275718217158620500136445,334986226591504507170974256626002563582,2177966007916359039027399922791763503747583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 401912454607760069008344557643095520240375103225515154538540504331117236474085606856748999791322666900888482161921462476601611669963655480228222689662799092987043424502233912550614670105844468455741767432297678424410010384473823588075462924874233487101044947535993587727051894281069002497230278644063254204230278038332843990522463107318360569105324242776738704237995624479354330900367518066592636990967110863173832160934962903892323315568465661020620140495017750254649110063114292338481265924122372031330615531289062822782650734760126105797472875440670353973082651882301627767317662618945037046632140087626158302333117879510301059266874571832086321563193945599968763227846862208299514948855265538177127253429475166064884464103283783053695484345550322087795263028367325616797237661712707213460921431267449358901619223283354785992596237921914103719986788254501036890987630348377288496446253527933761373697735297416904485674708406505639003893331714050965114676244792476845671237096865637319047671209123693030866009059902611294591739321538927543696074622716658386030387417487557555255358130239879704664266084217386865180349456470103529116468326828419374388073615294348642266662281719027591518842697175297034033935457633493686378086349558179909575423981407134684740726107073802563127555810552166120277798483960785063840706189923266190763013893753855703177668345165318883664787751760883591007670496043710630407883929455249639250664393053753824932623612246647631734518763189518841922609466019509230797378155951742599896236444988098544219919901929282049694370995425905454702468001680360179535047861216106942424413420858331941904394888104992122449908748511772664958198303653036906075524451164361937976754720272718883099775026221210066533153174303054083764815046651144962021871531599655607396543231689284420073318416591979085298970638859508358329127286424285496289947432911201906440259658322065505764055812632680216356468674036652337727352391451390531243556418996835391116896597064565057974989661652263150990048499774815526201133281516376729359989105149698943265005752824928635838909088316867314000702757499044800803881275722127876857088939579187819233565372694409304505485040871484434559756840151396799815620683100149577469486751443261517541169938430232750230892151483324680345835264646209644465225169309737346974040663614347495210097120736825191014697738372709532611211673368129446428487725835792208460679917921551300917294141453024687836752601088566895071341277556385109145618032173624976334747231611019662201791263445393717947254864597730262645865131654285421849698097482842079311205925459135721814401600873675020978620323907010018510179219960793029646976704737409321450079009496108560445204517772740172974250192972744585711455410195698160541519230427396111974038757900300291736155386304401609668937273114294383276511929940486026541259105981099710311309816208249041682801532775280661602188382661815176589309634538354691139516321891511334280336238218793422437863986305581664081673803492211187772583588037919159616183653581751208822533867625847869442281659081920699628282428129231825863675189735713151660253031348735715584778828097041739563849983146110697699621003009439220360801160565506674784662177365862475527455203660247469775392860602211008581322564485127712356012144271268854055962699210232844794396552797564870704892509825543226711329225519841237107681175500539419809875131944383148233250221065358)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [17841908446492996245775707139115049466559205889,38032207387576754651102120180723189999114994261188820968756072151121970745995080501436613579392510348665757798916,30830976061325863755319076650914314,3268289863133308068728265839115,1137509385371621685994188157317080332076561649256305165,291121134486348403863161126539186868750,34400779250852148744550678072136208,200727545010068633427437175704557556243,4068681649968255967425754493890851356075810484066951731412104011631949290659025429,2911758290802529200292499755544,233962301564954213651421278145123488282,2373977959347879584934389398718513078211101,233962302485982816232872466982086414878,4476666848432088471460024291872,200727545178486508832921899181491556898,200727545336963393126853765721211965987,2674044785497858175912212894247,904031575804392245143645056591249485087655456158093865,24502874109260193320881697697501739,265862475864968302991017218532130722349,24502874146735860711267074377716270,24502874215645665446969065070858799,249905249059177049409469909313231000113,265862475865002157194043504385235358267,380176407275923842260080016913644009504578146004177469,289791419692923541869961864077247124035,30506011845625926320801136804270660,4039038875123826545695848572025772919305540401818014748996131410025474281203733062,30506011848043778158188776342065737,25962752096817538833002882751959630,42837340469862738669863241236419156,43486615319706200879726026239840854,4061270956257391255217174201147440997613368238873817737291707266154993602094600794,4090913731102144201245608373309665102023805354948221721685808407661019363282424411,44461359499843887198057040104985181,45110396607160740651623352146137694,45434994447018386152554990564086369,138791064162,138792374883,138790015588,138790277733,138790802023,138791850600,138791981673,138792112746,138792243819,138793685612,41944676733798531495709248820712045,41944914447302065171209562179834478,139867361903,139866313329,139867099762,42269195287456958222492404841288307,145238495860,145239020149,145236660855,145237971576,145238758009,145239282298,145239806587,4009396100278750075368886149566403147254936251918143762623901728619897768283378300,4009396100279073599667414399863548814895103285743610764602030268519448520015909501,146312434304,44218049870799285927118155486925441,140939334274,140939399811,42593713841115384949275560861864581,142011306630,142012289671,142013141640,142014452362,42918232394773811676058716882440843,143087669900,143085310605,143086883470,143085048463,143085179537,143086752403,143086949012,143087080085,143087276694,143087538839,43242988661935772078342186262139544,144158790298,144160101019,144160363164,147384472221,147385389726,147386438303,147384996512,147386569377,147385914018,147387486883,147384341158,147385455271,147387093672,148457951913,148458738346,148459917995,4098324424813008913454188666053075460486247600141355715806205153137975051846849196,149531955886,149531693743,149531628210,149533659827,150605435572,150606418613,150605959862,4157609974502514805511057010377523669307121832290163684594407436150026574222496441,4157609974502838329809585260674669336947288866115630686572535976049577325955027642,42269848960903835281478738002481851,43243404621879115461828206064210620,43243642335384419916664407853503165,41945587930209488362755018442871486,42269611266746657269405941041074879,42919836864209926086590033632039616,151548543114655925068961911606091059905,42595338120010274713030112283136706,43811946032154885476094455557788355,44217594224227918884573400583508676,44542112777886345611356556604084933,45191149885203199064922868645237446,45515668438861625791706024665813703,130277650313516863535089566612413616840,159523262527675440884594720916302336713,167498630502384936122017563281205629642,136926386599331871045230000882409673419,43893095480028267547037878207058636,44542132587345121000604190248211149,45191169694661974454170502289363662,43812342201985809133755960339600079,44461379309302662587322272380752592,45110416416619516040888584421905106,44217990394058842542234905365320404,45516064608692549449367529447625429,156864157617870763629943417648714355414,159526507950930367488157768059916391127,156865455810931268328535888691189912280,4928182630707567498495693535,40965888174171163283062056981217,40371667275053042449159209652965,4937854627704418876915487463,4937853447112780567317877480,40450900274451248923580901790441,40807427011078100850341220881131,40965951038314719992515594982125,40886650339069606283747493712622,4995881887318973909043811055,4995890741756261231025885936,40926283763730436327334107190001,40926327285060590972342550827762,37191878787283050468083,25963197756440607443559670334100212,2994131061846204313416426277657773259178704170303369349190007118625181528990585589,37159692081219635016118158491751158,219333248366746843700448753591947203319,3644646608061341711345616720632,29857420399139886651724736125899513,37322020676646271670718814619046650,32291636424574613711617968346075899,3169281252668908119266956415740,3169281252668872081673844429565,3723878398533908730527935632126,3723878398533872701730916668159,5070913132336810622118589895424,5070913132336882679712627823361,5070913132336882697304813867778,4952064843050818288247934423811,3723869935610413541557664486148,3763492480381300689683561190149,3723878398533908756920510714630,2614577723545570838075144278791,3644650234838872628229737812744,2674044787859293618926168249097,216680227991626147812073671582868935434,29856974740725743914825768683082507,3941850147122770305940413682444,3307908780684068547398021354253,3307908778618033211142551573262,3307908780684086572792720855823,4674761435005335321266385851152,3723878398533908756920509666065,3248480404358026903089242706706,3248480404358026903088705835795,2753282622960598425473797788436,3446574989898129970780940669717,3347527697054273456135469601558,4714380351965818014969986159383,5031297842006212819711761978136,4991683760158820886944415486745,215350837716757361802056450171237143322,4912455596463820795851050586909,4892646137688395506226247963422,4892629212726920901417802076959,4120135278462438794664872514336,4892646137836059539611008308001,4734189810446059357422129976098,3684259480983130226464554357539,3090043417567351111140193866532,2733473164185317266431576445733,3169281252668908119269104423718,3644650234838908665829293298471,3644650234838908665829292249896,3307908780684086572791647114025,3307908780684086572792722690858,3248480404358026903089244672811,3248480403177309174984658391852,3248480404357900795702069695277,4496476307207549783285583385390,28559851264043388645279596993844015,29856826167367962444069992995918640,28559851265248772635984480359682865,25962603507745050016945417319617330,3644649025913053013600563106611,3169272794910591342927906902836,25962722379003041012127721604518709,29856964829951874714095794441851702,3307929330356966659838521578295,41216391921713714539212265485669176,29858083935000943687647064321692473,30506001937269170889557269914817338,29856964829951874786206165306413884,949372168452239588975814923234460190288544580079557767983752157469057161554819828114909467453,40891873363220765035519318435795774,949370177884195142257759283967242790752933620801189893266281974478992677439111753015214150463,1287202962678927056298359362745851655836206944544625472,168823957093254055133703095283208956804547094123329,265862475865004575045682733644121641795,30506011848043777960030395153748805,26611551472501989533895802172478278,35374939035030261663501614721930057,2341300877963929563555027906908830953804619,30506011845625926320801142173078349,285803330275256584802972368094839116623,10544766670267242386942714080437423178983288814222006817616,27098557114181036642074973939635026,32844972853483520617425207150003314545622241094246956132072584188332370366084993684307,29856974740725743986936152702030677,265862395022569459069324686621476655959,265862395022569459364706811967606887256,1481023850745307100354381416260042961982297,1101580559825538052023627637069929890192535368644170586,29856974723800339718400574065513308,30506011840787713996911619969028957,305740289611161949215212099532488086367,372203474579307724337596985681841820513,3479275619725248328983523385117586881175982947,21371373725824522494975947211683732523646617568887379142769335971997200408784192770921,244591987919657472651178308204752180074,8077682947304318553776278416458033113449022677029316676781127073934816583100893657970631090017131,353584951541336113086410922290035364718,26611719851690145441419647567270767,272548494638787163605670077500898709055410265655594290376987806834665360003380464267465584,2341268975356205881830385713793776831861617,3961659608259324773984574411634,33330640076540726029038783875640460515610757182617193850320943719816243498161555280755,33270079911962428083130548797995998911781931988884321927526685512368683279414830994293,30506011840787713978897221459546998,233962301564954217193286221088143971192,25962752021863695313050305719440251,372204367015233805325378681560091399037,4157609974502514805511057010377523669307159946574120469464220113322151997848589184,272548494505386534842154905446429900212370121411078898038206142627548906714664689223504769,200727544564406592507241439458740343683,28559851265248772599960081387230085,265862475865002155865607695309296112519,233962301564917944991317059540984763273,32453885830526723783090145503744907,41216391921715633288841700593537933,37159860451945310204367207345001360,4098324424813008913454188666053075460486285714425312500676017830310100475472941971,233962301564951795799655930503409701781,233962301564954213651331188558778078102,372204042546194121397460360335843201944,25962752021863400093087530986476444,32453905642403350847595833979311005,4728248039213607473803321072649480717419746206,265862476172013705378482625205320029087,751327671079381300143742187551609514912241527158018978,253903155390880393044860577660962050979,269408099156990343750078204944663368059641247310123940,3666789717468756055520180534594975302442822852179804280407148453794728,4575714142308980684023291909034,353595011675925481313622101479824364459,25962752096817538850999688806536108,1053707614467715893998977208292512382728836981757842350,47489730822237565450709589855320293242477733425583309436134607643176473525,41216391921715633288755936536466358,285803329839493228493781202322612229047,3248592836820578435619356939192,46826839702944776074259020208796829101930893521090981702463574285910283196,30506011845625926573037906215736254,41216391921714895419063365491626943,233962301564917944548577176378059789248,45191318289781158529746954191279042,37322139518890043049210806425490372,212690516020836418285482280756957942725,40242836246231619437187652528804807,27098388734991847698855393933857737,4912455596463820727671933408204,3248480403915305045320213468110,40891873363216485354801648857945039,233962301564917945138872986736766784464,348928272010818129802198241841128772562,88431287059663199561875624992787363496949429113811,40891873368057206183740783516685268,200727545010089187232423986059018802133,341258444614200919313745958197302217302307576102360023,27098557110553226165562958680626136,3723877189607836898926196954073,3248480404358008888690196354011,88431287059663199562113333663126607758584455467996,7777240503195994733058957898329247821684364648966177535599331403486103034055907024197274287117279,156864157617870762744337563727712850912,44867176101329992963947236874851297,99064255458,2703965711783543760327469994982,19148842992262549350840910433326055,496665240474640621023651671617535565927222959724208075660299759505935978370025,99062617066,2814859607507293618933214021940750292456427,271182714529760371142857923549102609389,446096283949101959950210032,1393964742371811505531895613827200825201653,20446768563411478847388866753106935,26611551472501694385977413647635449,2177945404801433382491942101056731835012091,52093929536524157817855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2221803205160747360580614031693458447581547490135449379965985792008606663837506123911356979169669440350308815850105383860895280083664816825023525411727690117116729112094896088474302637424766405635668801105916941066320537641230006105942995623527488294102316747504475529051310404560273603963175721084223091997787992286037301564544510253562424952015340756421472686052924092558272715751204495055616308468334699648890474894453948359764223045704224142302243341213268463337540934720222244122380679279374369130872615740243792481463371572532112460857811325257281751382839212491022172959208560802514138864985078989239682879192180884691479845559769387917637897181580750863836479209053379365134363458736497959735114686546147902656156342521686422290474983791938738605843643955289025979891058279448768756661147301734229449748896114871258914899272546150791092409356483013867713052711651111441862649431295950857685346769780014239677146399508785006677997770691776658979542640846200087040811374322182679000014887731259556310028971303339650308488033271094817514541457677552471894148192313488748687313202975661136164225554559886475932997437044976205243296284852352298064040351116303667492193693916384161809774831959520483855488119927507401813681280777849295193224279573232245924056015025685683122398398036052258471160935183106978839834786956219913533478853729474350068861299515409212636002667044955868374756679198352832422950471752815430607212270055011773225421689524291774922814604820828172699797087802732149661293292792847805769028804051387975912458302169319660985963114388820313270915395318008591228688105856119299086123574395722121884471744162969488277847765995165850818978168261195896405696101753379466567518441911946810693711264058097120716347096969272447621166845204094691556236558590627390245659456218127171978256491800621484491675163156380659392931451485870868215036186076090874479554814518756494710776542870604181712914604084994497462297260500484225564741742227006072715899431015809968294176211784383111249449558095183719614813752707453622727390363542131069013640123935415985675531682198499675618135021371150481838961030853502873714000862770263221820752048355538954428171929932974238237587416144136880884173872127909699399478687800352491724365717400063092073042618555907319346660431008123320235079118719322626095737857419432853261712893233098418752804304674345379495692531137890569973528473229646807720425635416103300575073404127285971944545088921574950872009370081017524777210994273308272835745764727059369752680663988538248708364265714225287356095825997751067472364904854647794933842725958030738473391974361763234337572884947451442738865232408696022355377860740874114495950598483599784815790122651235113103511430052550474780456682670067953931625374348298903565368011848815799452733097572854823645828757764906671686975256784488809478434072597930137347636749696548446194944261758512077660836559942443571468275730802713669881886524573129050691747912662829827611208632167919297913489101908027413078807080007024522191701276105553364185773192326473413705236025259886743443563359552731074605486771405650859343368687217929348313090259394977678077233495271352747245783881086855636104644077145791232417876632871142268389710274727823379517765641062131565326805457852591967542186851824718195366688636173746245972560241109393171713958489151847309558302845881608089254610045601960026842301650990575663444170233658142193794207340925695772655748965437196360727294946124705051610820508602359268290751566525588995285935389977487962148364918171792701870152602758438018357006927705283787675782958132054891392027035271997827262810242559454651275479429414358513425944260060263695481970162001626351696099854128551107016999327651847780094933660094156318660277116955355920276287451573594470839321357027357048964501726156418256668620728905456285134983579097240926207571325088541316958937984539351691116303944901851025726854363716343757970468893892090756254666267520323190633262705234156013227294996526140524192853320793509765008332795222219334517586858453052321909424625400945185675664121540736387863596891700707294090248012386843311281199900051623250039157951137630766665306891591072556176610089047409537394525252895215569614670398930845577672082412492330051959334638361321527022624258700622986854984082693809951884563291079051372088192995114485619525882727962413414710121741625741659437792605721653474180335547037018955436234566535316)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4009548078390129926013228031471751899528190628386081665023077289229528196646867976,4009396100278750075368886149566403147254974366202100547493714405792023191909471242,19148843016445345784024781799429133,265862476172049973448723401007897777181,291120891097433160043116039172976743494,4157609974502838329809585260674670433028904479543104639882594757113879287188329544,29856974723800044570495402229896265,244588336937369965121498335071832544330,26449272401930184010181749831210129,236968727547448260767086522290024252662352056466834517009813836950,74374001228800903534573348592125272441383926077588177592493591945477753928290214266722718592027169956,28559851264039846780347651235779750,212686865177184894020486337650073015584,1419776809894724649205431335220876942573610715599335994265137369555301404273789267324506301581314636363357603086650903284634313922011,1043073832917079823811676709905159047891541433422503133206158486827537783192001393725085423071,3654487250211911852813453465057,34753566459997112650516756537188129749740907411417827211580908,2727366897837371760809256586633938703463576583015955819545269281514357330903864825,21156343297058823131405357060696954053410784340962451379847540128798051396738201520439299760830668889267559936904699109447167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 536666897261270134319975644389420544243769598925153377954535093305759952448378483909353452240465521843314657003917367143697413196082367623950396716960970998550243353239242558256692539515095366868438637607413116855812994700491593191925325927023338540359174861445819039184072772296986540203507947442631312567121227501011286652189694366412227149533837426801692936120617505786018133499107016939621841843852725729147788247015351184636375369075336110843180617251892222931705236429253048697334281810757718916119783034302612519299067162789375337674679315404474954374323180545226054487436188466270651474994518560342625101754530720047542889403589812248767577234776489679543139074297030837487420458614466087643914852242163617735273491540613954743037424704653847474112841769190618164718239193704475101364701211293710622758449273822964137394769305830895394110634266830256230652905609198732512972350309673922730321969088095628229929723571639694006696825599155420522770690053464681924172705058663590700872877351002261844228902810550408349583042027448145825633730312187475285131442719518011555703235986112882295847005679593095241317258294641194593559155745619913081866918468492292868912388822324168136743695685477442432511370930098920158340110723775210322138083627226762356146541767378623968767798833283337632704176122057214074426973658595306319798063515849842034741641853875553049495286644782871253688888727731012387694729181496839055330609982172974707163161465662197199350158680461082852009464801077245722796324675896427499474896439942551344625799230293288536108847148042071593527609008700621126241602219616006014703680046982822715493541725785925327986007450736743366409685940823258780448718633338453494020500635035797607303312320350162097890396777650822271508870641134838592364719651268352281764942642815666574578381900368700353627586604365244033362090727210732753770128507663825976270392340289311831736973670496061722377511283048669993367418962466693322697756661300672114053872419641195218272038260048985216856205157065572887802621501484820058843151915837650143151176588296341940022544361185131863507768489254261157427724632961294936480603063832255359934334027665216507516377856719086850145003901481062196353795448861660767369298304105935025106944021389056860175993260436593010835271114928435950992405730426737378471756470495074599019214165909749381098380401503952453414954682742874465161865429856285001221520236700941308503876262890812626234806637023334150162817739226746219411907836830280836612350733227777777720991920107536444921843399390522563315314411447130245071298422102180408432397396588046357026212377908674503619392995024887434273249784826799709296278151860691866065234801356338013200336124859289205601301155926457476705774679466561304431286501849450693129886288485985097609253908668671037616027342072320634854373349915418420960883648468855229700134012796985375300720760556899362)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301555014424824607943530302182972,233962301555014424824607943539160553021,289791500574969112473386983034631886420,446104400660633770826765932,159521477319078196647846131822777865839,289791500535351403996074101564446774897,21156323112148182795565717887815622754865522483150533286648497415153847597870509370997932210886032951654546233783985350219378,4068681649968255967425754493890851356075810484066870562131801820516916944345142899,9024387452232821558911250618473614195940164889310489745016,4061270956257391263444697036805305156639175035816624777298182230397870281919469182,29856974740725743914823576639248000,180791640716103037802978328794078910082,26611551483382321910427464744834691,233962301564917944400877120798183134852,3971604240612295381216374363782,337644682622696886934710375181049501319,25962128096455789640779783964759689,285803329829580036330057194135986017931,29856905399158139737067801688938124,25962752096817538851017280993007246,212686865177196978851373818865549481615,200727545634048443732645679314963469969,244588255886965757657746647278043043474,25962752096817538850997489246410388,7780089387377284087719733629165074478347994204383937081225494095419059324513940674206717327436872082257090200,281811264772427466086040704641112741530,7780089389564668332062850373762587257006681084308360952858124917050370623896527341065621491303297890496288414,29856945013238510993142506262533791,10794834846150292915268020629002363708123715232,3723877189608053087101741962914,372203474579310141894088338353777874596,291120891097433160043116065561255810727,29856964829951874786206165037913768,1287202962679106736687261877917840783126101621098419881,305742967166545125882749791263095396011,16415090826825700055800632573809323406120720044,1377018814961397298710094143134070100016189727008233134,271175493397689143943090824959410083504,3723878398533908730527935534770,27098388727737259745465289083918004,3644650234838872628229469378230,25962742186043669632272908510729911,25962752089563983933305310782461624,289792230989307687936742755783931467449,305741506674584039602324779197553579707,32453885800303577860326058170488511,350936555684355638941192705867319154369,25962742176372263093350481607530178,29856964820279139559226904380085955,27098557110553226165562959485933252,29856974740725743986942745207379653,41216391921714895004714603023603398,354245183993957794326849152608494524104,180789044280397931634582743388680099530,24502874167286566609022247913330380,85508105368150102447628187303475393256966192436942,289791906767859638938543304787067803344,212690516020836410021178788556307437266,212690516010915964745421141548668557011,35537247862103076625400500556863189,25962752079892577412450068075026134,25962752096817538760938691644266200,37321971167507476194809173950994138,271182714549567412066571908728794912476,507520748840639014344611451462100057288467020786611878538998908006677834274526,212690516010925636152086164764332398303,3307908780684068547398826661601,25962742176372263003291684005385956,244588337076025294150126596262206150373,29856974723800044570455812831876839,566724052840124885009260776351735176630520929734452485328469121685050854324238745156667506889966006736616,305742966938749651101484358611524523755,265862476172014913714006429475520648941,212686864563100137711684613937781184238,281816538694100431234539093872640005871,354245183993957793293813470082250151665,233962301564917944991317048532981880564,455767690506018993347860215,2703702151933648721566110947064,4912455596463262281318677255929,48260151659176128841446029110775328446366223796128174152133543863669659388,5810251954331571620831578367954048125718729840750379148724678348412672,167502038204720104756529083238304880386,384491654025990556707067279890369155194365003217729017342296008905204547622660,25962752021863400039028937999554309,25962752021862366931282220647487238,30506011840789780320504644432992007,233962301555033768375573541551139198728,29856964820279139865504664390113033,29856964820279139865489271227324174,291120890849837898483404235236615853839,271180037271499730046202059476307810064,29857420400348812579478538015905553,22068687851210498055109441380161299,233962301564954213651187057966533351188,233962301564951795799655915099240568597,180786691055409991231495137509729638167,1125555034958903081459006427133241683011721240740108058,246647580843333732037695259,271179956122054274515806374113321948957,28559851261621995177147189905332000,981873342138933371907235151074264588857644951395211042,115889914292504289826386631343657567230582717382957750642856686337767660820204071412995875,180786691055409991231495137509729638180,30506011848043778176238367545792294,233962301564954213651349200745378912039,233962301564954213651349202946281674536,13732644744760477662857886165045544297675492750495447062314,904040344814216246511890287541567807235314452946589485,281811264752620426047860531181550573358,124842279079158096896460762823175025696616500304282227827146201561676694060533425289828263,124843250458071088114059068063944667752911810206091636395475435894715246930695988142413771,29856974723800044570442618959861708,180786690877146625574670626888589121486,3169272790188170816862733473744,1481023850745188249647686326373312616470481,30038678468515626123164221926087823901129336074343850976156409692963313619,289792230989302851790598324310127548372,124842279079158096896460762823175025696616500304282227827876437657438239255015072269080555,562241828991965673479931966590688924545352978357338909066918266034656261266054106998125087590472490424318,2308611173295733173773586747548543959177215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 322510364277788070855193522957270577849262709640412651728830482860831833553567019070198806527610451103150499351132402999920357050816870414381169596750263743336511793276383750951707941054351158709666842333621534435567550510930878497010598914912868135172851628333987199252767729564429735015477082704094318485195758677101846771024201318875819678403386598310137686794965811504891118057175904046095462485796776335302451048610847001111715195979389308753106303315321837338020841053166159004473607962734916030866117220188291572703806935378657022261443015718329697721686758351140708432018262095484481879603713929442321891519638839151493387405104033455714924468723241043099976651815546182017348419521034481140804700003841477514712846486810106206578598426303809305126426392769406587246280461667838787335084807781902767732638167649955955160346019828841227835400357765312913096119345891012812238844351262315607824500614733366381654886921621743103402521291027749516640509102766366990227806658995044344392654688771154271292915338573873835643590348252384380727775838490907321414264273823316501001380327032144346246078084221216986792503264258344452535487906932904322522968448150634600118056344141282377949978669520253282404363346580326139370804898394500126384661344261145799601970122722693861728794335583288557335035207681314170578692271115261182677720913027038596432261022686377098360700744365824745481617988606461604297893559230054469259697283373238248249289455303518237106973404619353191909721756429868469198169303077500710255074019434583104645116125398387784668059047370453664284618240924771772776027054713791287762405111543727593493943890006391884103740843860443239345163721476084341818395322618050881729694270563190358653373243365328478938539988003227662371534307163761558640191006164859121156113404858217612733464444045444222646948099948338045608435720564849505352920306765703929636740567831480895358060277155273709052700248408074301298577157794976834004006065894200665443007961856671740093105766112601755462109673041060496060216288609338660044456056141117862325550340747932962795123114089230655683878459183847855385996862484524415309837609189562580558299518978286698131791163637740109833137562146387002803158714839828666730584037804525134171396549914722267763624421606996281376014012045997939253729820146118827312237359439412808378406800270383595654085111136711817303864663266677858352552944129315324861727585272058920683162992568558577495401760678847877144920147837531133099203995014589069504545916037758330480759699934682780299113797875171118784434476908884264637804547355430429759832871229059060247784088335768031570779332318148199330400925535686243177314823467476003751456105444644493603088468819763850895297021257826820605104833337167237610278516038224809230844432649073427291854667991185409252931594003979773798747823935322933534949863888862521278809748971140880344387789823485492008295709705665614646183508008190003499681875304930404488466792259420532286907555999463269262579692709448392439801854776953716226411880919746713562143856109300648688596387005623212833234742328842620485821367784563383836825827318618959083356568416680423255941845184222179712169675285372747085614204793505779667351276772069311089429734119882339257555143636092124315808196931571264527192)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [271179956122054274515680266722927712312,8378023528173265959123407413636708847670741979076034644868969948719148873677945405253033228605507,10544838505994917615988695301111162089145938901406823225412,1287211729547928504647561370817046115738516938911127622,281811021314183953288591506789509634119,119857585710319015125355296985217002404918193133692,3644646608061341673967591004285,25962722379007763540757770020624511,351586728002387961548005855961689462930,30506011840787713996911622384949490,10691910169163352806344408622477431478374183553507003209972,16415090826825781324099216635502869290706049273,68632768742795394737138953532511837996983288548315673322967975534732305431926341221448190294736607557,30830530399281401352353118770600263,30994037522090575153807239197202761,265865153450081387399248813215248292172,40242766921589419978371396194015570,271182714549567412066698020513477564756,34888101777375073651259213396515157,265862394705648344612942549387177367897,2943916169519694873247561717574021342166096235,8077654428303144494531250431586141420237096339343823048927599105598016795106692234387808956356972,29856964820279139541230102888585581,68633302764000299864706305938800689238426350683848587113050674545263048032641909642070421523824482677,27098557110554702031189645816437110,281811183622980802515359192178484320652,730807376488278913290348308881837744233469173885992099585208890025268252460224202831750630079699569612657282651634358871550847533914921336131752458734115327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 69652698639073349713364798269655448899203217032554272079237475580159427691167649943192964436866256039801422424465213112269646517799520575916164023357174267573309990109609333159593160068015182835294377228367608409189607417196815385633301227070341875838631006308682438666133201065642267183645119579975245078875997351402429966888996296003250251676614811846102260068593067783457740841759742371312995175081410305913577359441352264984005523127552369222214895720734060693489333206348834963670212867230483185908213183235852739307578313002498912184190719131795325467293475055431922812766642993020556099842055819848660212409006608615295838778170412696334811286436282946477725818615229388995649368529797345122410927497391771439185983027445255160498573248379451033240775931579536106567549457966116367129585190878294782971304077338427772457895137298092484457757095866303209303923843408049332907747791808768319635701155840915015752979786060957896440221315719764784552205021910009969075422821106632682812681395550440503317012107756353068066725572510683745313648041266860216584323344454138254547633512129248090779985422857445431107356075618392678996796719433694446531436685072807811921486903772413736068268754691875070999324242775560034412752275918379628754459834757363418614158831706009042541599198114277590354740461023721256725130134703568449552327289940314514612958811000069587208689386440270559321208163836579173616153118202029047127772866127355247331104190821644714857688373859077584504630011400220857263420168760984053303449805700985312586799647966586586859697933287362841845007345764838677793142940480090763051568841253597296682156500951348818880967476510156565841625025947756211156373961997355267691344069149375113793297489461752403229097669121484317105344693225257179096070803188607351746630640895013636622322253484958803297257389213435337213167325878768487584503229009917174187269742138322432116436117448837077263026694012753913107943929303928902546180447250258447274605711068904626588602132196943620898220194527431514497202662765394101809007308427939062104026439180241688919808959588374084951972153392596492899214668027633631409477351005549235663285116728024977157291717390871785333259081179640625877069253913850426547423774885187145274204752069739645821581219052329559222586541305926370037248146814862222240827579456924000233196013011930481531289517440500327840218394887069656256640351029535094097401050378067560887152755160321651118145114617689076550251719232256643120757213825977739058720889490692832772317148910474995699559644942160696165824538205927026992502771032783143564887716843301157963815440577311767032660255641250755559318667559663735774155199025357892065457732284112228156532559040556496271297940103120724514466952075941925868868350814925151161518422682995763726478896196608759493748699390593055889335662689156927384774600733932632166545499288802225171982404654951627507653200)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2373934754001736534557918603079115039447565,265862475835275876673440246468148992527,281811183563557262187635827371307965046,33103021987555305858152680596970104,1644360053834293209694398007047724105931394,69453588535388801864786069118398115048937370554949865422109399367717024851708106258296427182773344997,212690516010925636151978058582066207465,30505942510100885079679265815665386,2341300879343272075559443289259857728183019,285803573386873259675482277098955414257,25962762000337853134059480454011634,35537218121317955232211248051067636,30506011848043777960030401059363573,30505942506474107620828778805762808,218001829662727834746766376423557012217,233962301564917945434110974904051735292,200727545178482882498184913062997465853,29856974740725743986883362989513470,4009396100278750075368886149575385171031847299748495827328602867155330984675023615,23059329904700641910780984190823566856069159680,4640293040842916450205169098450476572067522037685646423315497239609139091845117338155548678572966610607291129003855944449,271182714549567408672370972777689914115,4640293041143805120634138560222096233343520337418524611169797896845513694948302087086605497553343339798904282048563878660,4536115777825355249546074102533,54455112777958980426502,27422946905149826026989546490665736,1796777970620390147220853648317498022533897,484814970777868088527395594,19148456740462739592814643741039371,21905774902143333542426947486849804,21905774882800077508576728058010381,32291636405231357677767748917238542,23853123972658047144816119916894991,36835133924361464179374987162000144,36835133924360283479665662222244625,36672854840491326993900825301064466,25963197755239945819331059543710484,3169280050826692261144004303638,3644649025913052998207131884311,3723877189608053087104158898968,3723874771756197649870732565273,3723877189607836879129082043162,32453915507237153225034192329906971,5239102497590665219607001963292,3644649025913053013605127527197,5437272044353652465894066199326,32453905642403350847595833983245087,5278687557543279717963870378785,5397655544949697129464526445346,5348137943378281918468561476387,5556111869978225804651614346020,5516497788721093635854842370853,5120233650661538181613068163879,5199490834480320189646515673896,5358043881839388128300522249001,5516500206867916803487610149674,5437269626206829298261298420523,5159816296010221388152397011756,5278658539781617894542712937261,24502874092334789106400322591857454,28559851265248772599960081120140079,3248480405686318590380841638704,29856905399158139737067801688841009,28559851265248772509870494774729522,32453905642403350847580440816524083,34400779244806634040597222914267956,305742966998171982208312261200453180214,29856974740725743968868964479966007,28559851264042208053658877703494456,29856905399157844589160423312759609,265862475855098636879760462186579237690,20446610168748161147707222080232251,16714646801676253789700927842097980,19473054507772880967357754018110269,15903033485536726505748238111873854,35374988619123491063346348387081023,2003795266946496588842850655980383863053120,265862476172011286936547585587996531521,180786690877146625427060645501893745474,2003795266946496588841817638312256127671107,949370178612792325812861071573394509482954669063254093701089772426873339722423974333953514308,1377018814961397311337922372282001047773227418799971141,41657524977319448158416254658033963592196535982920,32886730854124797821054468377034102546341315058505,1287211731688832716795413882423629771671471279035390794,18724210731922233052941884120921321512373330871148402370988379864645238577005310669901364789254987,1676260544721728074391595157167801099542558120644516685,87588128273402520507124119655136813270384987553759181552393038,447606166683197760683615782468577704922341420401486074406953392975,5891131794333023540215579413215107017739641274018000866167989179161424,5729372114330119701447577322692989233697818407482757431281367517666129,55635704398676391730002,330041766593454182076881747,27422946905149825990960749471701844,26773830569670458128924066040617813,44867176101329992963947234995575638,44461359499843887198057044671306583,45110396607160740651623356712459096,3169280052007283877461758483289,10794834846150292915268020629002363706244438874,4728297049179121278206568344148675895746468699,16772077008469367557939073700137227937635113820,212690516010896621932307325074059074397,43243434330021911487787169801673566,128627666623434717813040380341575231875032212708192,117320227681,25962752096817538832985289760185187,2204283805592869737306224015912860152873914897347888682878612050041172255917405580640713448292,350926495242691863256592653627729189734,43893095500583696027472894103886696,44542112798440445962242664922520425,21905774932368840270103697900542828,200727545010089185166370624408849193837,29856964820279139541230102888487790,10544838505995675841330097640283221506023319266025803094896,388070205934956382462778227,33103021952493062383989320865028981,28559851264042208053654481267596152,269066017615737000897947296972827030137141311192583209679978171489402484461215501147085689,265865153430275555696502343447651556219,200727545039833596032168960623320177532,29857776918617645995666512285277054,29856905399157844589200000361732993,30506011840789337598651277476895619,4009396100278750075368886149581371481738354678101295861126579549040450106360765316,44542201954304300019425623144569733,4660955911744365038853854861554956865565911006905892345007292813489174207659624251773982623573692045338975110,41945746405877330293529838218582921,26611551490636024402067829469485962,244591987919674398055284646012853328812,244591987919674398055284643804702350253,27988337684532698317588513942591733037873824963935078763962417913072343075875636648890,30506011840787713942842038577437636,41948588736767976602444545603509190,271180036964461581656322210144965106634,1481023850745346749501718801246537436634060,194750936535881156862761511874672274102826211318736,101210692561,30506011848043777960028198278011858,30506011845625926573037900309109716,1287211731688832716796062939342823399691438275190594517,27988300625636387869869318370875445469485059498542564466282867907931679917560723250143,2308595886605814757216916190020372488526816,23059569502703561583224357057891538744301951971,5124467356060831217446375939265631212153475650655909250160151134187405015821953628048133449538974959486996060288128752612,68036078241487475186661,4660951427333366291469362774819007660343760654961561191188742529347337574759053613783909045990747563865775078,1878272012459475329634084263897430043762279872294465499502181368029690414427728942444790782951,86177717224,289786876145961771415217476801295686633,306411555902646015009340804441276095468,306415612879782658265740030822270901229,6214651154338831217751583594259349896982912016198822115359009069767665,69296061313586508921942704890083168246060157482848629106770022626035123301450428464260823602659835994439730437107,244591987919657471765518364900140162036,44542281176419676068179488824007670,204330222502965425019979556821855710868737526814858519357728667561015358893131935544132288481993101380901378876315885492243236550155725970431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51892275564037768839115496813673102013065800552467560528240661073666650295483155501304610605707267253452884264745426304432604573897851898714654815700305144416430564616016520751708534108170897587521589571687177684381921704161710947542670161675993527128222121717905236987316807989015892852042230751820289062632177676424900163834986578899359174674167168232421410696041028936723820802487884038274363255197377517029750002271395024733478084630735437475654596534208745201973230124940870387792615575783989617801950719483356464462590928463069507226918049729774143200149876262285148856152325957656602021270256221866347173171209241388413838023638874045569086023992027033425157486637252682445147457801613047658378584131505313913115477067876283145941619243948571237447507393563048781378989218124289014320345488234797464355950035797234386410945088029337436856853489520068987030391528055046111610863958094147872328335887539596760184316859957726921538371030180565162714331110776636169452317691333003845129076917300636737356968661349424862011165017944247045198915453994948776117172149693743134502605833462534707841289826543201589112855517252714177146865896366303175007929975125715652407098360722117290289987360461044386505038909344736334629151603891715705772246153982928953830484182869650656956531941710722800161471150510537674226511318845833248300555098594089675744713178919436369397515859839660422518469027472556422168155139465555706792285729437919437508731048716490557061990886602606269930547887580136909361315481339035897903314358276780337706282720217172851540259713639166787017210778935053565107473911280885939929064977136255309510772797910658138877896570547077723003597589324807669547660379598648135420276569282624098326594188102269758703242274930277526802376946221718042565847900583205312815427894281342652225250215846550907152220224397439651507085016111020765380310183289228325628520005364768431477290639739746362539324829924664897021204738937723190426588573964697007438402161286936232336433247491483588378862694347744882669648081260887800626252093041857958090085545079763838148236639000954878890327846218986456704900754817581813409308561507183255570924101451004317220469457132971711601876755404890152881836548260419338297874348506197770627767096766538396163656195477522069080290885657487676944350628594066044306454624078946774411204531390862626619924704797426018888599421320194945885547660160686385922959104987917582435960279693772760401654593869439781618888567351215737470976312728993668666676286404744582693423892481725307831672840899630065019621341715756205803337274193023708764043053330498385311955029295395057591655148738785036083727984466596332753525328024509906323682008901138139042568112274462720518640726200329041889937000899460399545371802844787581230898679803945264296207393551340941964878507125270594389628297639240920136270159345388019967417357542627605302213279202081127771804737991545058834886382978978730819741353110196942300843220648326675174895333676436974050301602870924010856452274053376924313870723042707197162621018066400234438653229184084969122467122646055284114450323302577600000900771228073832082257612059478195044352491698886085504448326379730325500863476420543570934426663851957159717437805864002868132077338528064120234110627705494794227110358576033987883279916243424402540343525788205673280131717462685757692761616964484757209902074110353767182761977517635367934192938015920662544049610438825546373943285394063909913408418467405104428797665052)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [27988300622920743931308233469232896675460950431072256910665541383175663079281576647734,8458991859568665639885583607227105908854112176292653168936869889233015762350669927572714135542705676007611491,9991675835614252638611677436961386096025934952,3416558698879714693696966253761579567259235230985791633185117117728092206417747072,69296061313586508921942691957979082544912962150921681812277928684979524547577053869574191181344029007355417042109,244591987919657472651088220817162935495,92605910960127904675628810836654944001165225383017458204843216,417058179123967634713745297428424716406010859772455167656869378132243981278503,2510123466684642972023163642691021133258037,324351753498972884535588618730468547906,568963797281905064875052527646837063088918050736252416603253222149644612074892160116895555934135229980021,77717035923638139284157089429299384638385274793556323069945316191601221457358278520862081956311790451013080685950,567673334280914121197545934366519259530419325874430805834289686828688118075516825923094102257603850559106023761747440,8458944818367027281055377364902698086742970205331145542981836583269726336864441724857224744233701984079814139,126054474879104215326881508592676160351706419604022587015128402549623803755640596009599499816561548799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1119816502932850723961961683719011644965273863687108487483183832197932873134563508424451895919603941000723459414544819691731675006663526853025977364750627657055915167191530780174560503726682408666105177351784204407746393175946854700705051385453279144185187516857271108775234590103571638543037618332989482776684786994485516800387931723739878536754069545555748592748745838791637517394805157796686328627028921612901233977718485292930558479046655944702804474835265457380638725501469054432431913665424772385707207275590566459625342538977107508821002361634671990556364427927767486171732933016194714894306030263316110726789671929356712115939520006350768033604859256008825690218533563846810118163531886387274104961469804837533702164839102305481869888510780758095471937842825292741348370674172789843507614158190270720875812386376267630685306315148767116289660951706787480393345170097755637926353146606948671941131183643637802245652730739398470921913949403958820941391718020200600879885664413168182186025536291207773882193868658998413142951580149283831856974325130483612694042733749371012100317803928505673565400620826569545492300719596878761802339685049588560301271561703141260988280100751463814178079407475219555360235970744202318850289570328455436931155536392934352322096852600540656312716963114453212263989256585786303972288345283135595780135810049627665872946590473360107349035459325844999839943319037237840390190446554867495353769500538901999211332656499504363740976064699841590438647277199265027127495283864496974686300081515744131887526962640696135027056277049504114603156327679366308735870119390424099734349191122090717239018756088674527984730716151611505816996711886435998373943685264571400176474635093129166453494044086637848277637007756129535739173878368997182753506512443233269339039836575522093528472683939898677909582218471467127657682768220263702223710152626640917576286379939702104413126348718126665129131449496978629844107308614205734167601070409247599115771165113265602983692016030232984350211710570860687919963945680749156868228646256340652886360531384873117113946126040940969872687176057119671602586320249685683724203380878824036563670392614401006081975245750255362372490636530777937290733429984076427643589601576903166954133960582737072693342556016363819069249605427811603632178915642736223670170565244662117513530949127793997101627815225854733203376948356247706190335326722028900216434883578283267679128472074570003691803207168507628820565551317008507535247344996531822165615872140085896889352458543619273842145437559767708341984708587012602132452032758078442309200725147146385766673572331213699160026749201643036501278762140987704800375651626229769241374514311342769914123118412654416382658838573915021021423987913133676145425607992070519549771774852428654064123037217938620696)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3416540603383556355067469652990211548213787943508213549452131668733061565183696390,4660951427333366291471351460680617986372047521619892185133097542785076818696703334596320336080534381487300239,218001829662727834747757170540064907035,65887010150625506511631089732596156705984235308453672570167217,69296061313586508921942704890447418663352481683646028214299432421030574583772704624495538429485880547915707031504,271179956122054274810954279288916680658,187094868518552987273911242206696292330625631657939,69296061313586508921942691957979082544912962150921681812277928684979524547568413644133432523651829075582113652692,2896563935017990779398043879188531699064789,27988300625636387869869318370875445466927431633213484359426419450678184633162841300954,306416911112359320639798028165518467060,38096901107911600461435657630518164960985036657306725020764661064655064525569209392198933834652121532324459552629228633694207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12689187826046578181058154585319090512348695967367287969267345425838654184002886863458495367637758418106549583503339621395174761556622604463094676328744834642756520516085541667066203029684341523633032906440771317923760733461439467277238490447882849164816916263824529591133661767687772458351270559794636098855529197427870030456553519055319268510081621235649240230835831553551692828722927600989727505087385762742554225987655704353510806161751638664424112748206196490668910033809615885714898293973982066959288687579563347577198231491108037551630780929732889967962374367549268514589565210320785919940727469856019442723943786681848996077028401595545456475258877284453468706037327872107029483657165131749849343363010274074657653724022931238185732522600795548773466322587525877839546291883984278847562376218540458828879718215263363253060338872852399176622665194592967428078664838635683316548078744390319444156741412192224267827604869449633567182295152366662663116447058833452166056953512425935936308518006779846580592565132332735248263406656388428473052454368486991559828477448801340299460074607471389824489266639582062208903532804123811887299961329350571745714927770650336609333051606302645645735651175910681160298390493970998692074845275779023804443341166036772385958669789175982723545135368011899112333892769466849013011038935758344377058062693609388575758613576130364459197616658964482819015384468140268265304924301590826324674431592668937309380289393497295798258607030557367011155774006200905584073268744296001169606577358990873047693683376227975095252211207440231692882589681160744121015898655274182570867539823834971373250985846017579441217369852560143961589717605128740672569544908870692978974918501659856212069075273594559719752509285766530288180229655646529154279985487510784581628774526155403946732484236661346658616068680516735400389960727194751862921947081021874441488159476883399464933979780178123106495533919707167759823163908044713972267000908475792598363293031515612944017192787148941771159036866661788337809909150770470563607744923110177415049464598519865482418495447714224844559023072293222032590755891073398059563090130770589056466530152082730001585813180680820930755447510290610595048909761907206351340440547890709277180797044302660812183917183020290160717300465610019540378370212536932741584005943505521882423496167671449923037167268849496020374508772828120721794558320689760547513086004784775869421941223456130748835582755575934142416008556134947388177029743177115307921939149323874531208878372915809848994724885359854066411522084175324787203399982489706524722210251029582927398715364580949907122339204328883991954903651094728717759801343112450972300900032274063986261864724117991541176826798617805248972796921767283383933608727443676116684156632744166724377860237652564527744)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951429520817277266668112659469197864797043082569770028781320460538703399514196432066593441168437111005247,4660955911744365038853854861599421027833040425948543603250628970104829881771230228365134335832730687120711744,568963797548944189563273653040876320423871973953785733525034696176801101216434080642280526134035418816577,568964344695373359678896946540655241418205830152816038446370797923677954926905712639486417953417500663874,4660951429520817277266668112481603502097407212470315081011174771378295876656909680100537703982551456643391555,4660951427333366291469362410568590368019559857562453661778947533896055252482893379069082219946194087889182788,566442021587263353613170963274705721983991853779831041676863746135896373634684323544983647689040411123985604885454917,4640293040842916450205169098499368419438968162475942052130811196399414936030004592257120692141333120758593285152510681158,4660951427333366291474336007331328447687951362026849916445129535527116762601658785490268388913464116900896839,4660951427880379233679409776434478573222162735371104407046306214482910836311245853829811552925096919783546952,4660951427880379233679409047933643988573761140572889348226716223580346191758925384400157900835989967830360137,9257991735428689908012779683415144125138190189306369668136931125456711222809111390353149682185171632234570,8684547089407978973728494539518354626055357640592510804404568290950575385291015808306101891485975472873547,568963797281905064875052527646837063088911467111085087520094326730952290331709626651230027831889000243276,568963797281905064875052527646837283971774258737902823958445069854939179988056275878730962254920790679629,4640293040842916450205169098499365435499549703756089119837322315474374333293099808170816049357471761801611209952257482830,4640293040842916450205169098499368419803218579768266252928210303928824731025455874579396852376047947584637838628487274575,568963797415428701541113151363350747601238699178544928728769967375715041842094605157954397013817319071824,568963797415436851674311434946842390005521329278472495004169234310108456165747930255791438410775554793553,4660951427333366291465383581843700546666182934642130335051892068975508646087417766873602422116383980980904018,4660951427333433053293911374166321872994791580583890592637224662511408498220502503991127743781250072639021139,4035078225666242192098489840985167346809387773420959802798296620847732708453691220884588076904975580615630873654544408661,4035078225666388989449202645270868874027431797787038470671676451035357084054499386936677279403161196098889512789213290582,566442021587281273211646569986732344223314896728771926092789375317329537093347242401116860397546813362059166001242199,4640293040842916450205169098470849916134535774560508013290479009674104173514132767070490886085086609387951124741919711320,4035078225666242192098490041233951467071471588167602600811560222464810934981845517166736263917352300977506791633599963225,41724558034902089925937801005411122580475170187385137653365554758024068868198708720033272963651026310164659502928074219610,5088404587396942758549112055909285703969453233041642414810372204446512903242422505519739035744178738604031587909738587,41684200529454059195503099527672100358477114040336761573071139323258844629945985573689605036728560459328300442538236551260,41643788846246701111146652661080853430297659426813288838310759793728961739596607126673924114138683770383909991866397991005,566442021623999648514909492214610992262551090170264716141269631557514125839333925957884379816983114645994980394508382,4035078225666242192098490041233951467071471588167602600811559218030441578933737606072021369774097979391185425773864525919,610769579226742023794915038502097840407488721001613847149975851985479737118655087980586998182042185770916973897687136,5003424393025470658927943995409185510075223384885997120216907616566458023229923272619047559054104983477617362646232834145,21156353386434433513708095000976974115176370359333317052904859497132546231568848377458769092432318684132571655755046754295906,492563259969023705090147710111566341195247996050323871000118835483860752648536448011869200152902740006407114691027043,38182514099435811424479523628067423021694905429347139515926260697808979873513352245061833842441896508229565915236,22478465324013878454440178927178247004212099260479395457428648168000401636394266407288798748714530600133342093602223992971365,4640293041143805120634138560246541163050563011942982482941522607733278378417849256639821870613256748026438568849908539494,311421651555557087659738890890401095394010327251494671399329665905715301032211703361322313771160515116388606913787238180420952167,4035078225666242192098489240210293498172097697679763078887455930581715630319971881151499414187127745201964548206679400552,5124467356060831217445008907562641829700742836763960736806805403293096758049187521419127228914475349534981364552489345129,4640293040842898102216241177927275533539598177483010047739462880621009659477616847798284944693179076457916752186308665450,4640293040842916450205169098499367922115731752689299896748563049578574835573853794909403251677356227599096272619135148139,4660466868015507119539711808182975369545012162696012800168483551854715316529673615442291138923092856062522338509425057900,610769579226742023794748140068991801541392029557730839449341803420028257024121979041987445489037398107428759160332397,33055360824657856037670830417788534492321447919241173042739688035219831578900366846228594805289021909107115286580906514554990,33055360824659058601567868070058970040238418652708300508219614887047872247963182999887181533823009891865158319888207815221359,676028851320985498922321966133428691211734789131281128725183490151458713466977865477853382298214826839904520331436144,1032591779732503129868845521777556576504006417854428820370261242697902620892306647245905165713831708696689,1481004571746467187767210688394810408149106,39004864543772348139212188520774901826998034713397184708830953739720702337796375381400778812662664469198300083990609069711498,15387285066558254410029880070817782975189400967088420648184262887999009881920169025285736382963869,281811021304280432974074240026029596830,1894774640644612860060940560355560228561056,45367528243376236193150254670336926472178973887202228281126672162664387979023241442045683235769563225888146580682165952028833,417058179123989027679061261833589222120933825288043292935153560211741295943847,30506011848043777960030401059266742,46359112196561609091578127632386083031921580911648650110053645355575996665877708460783467051429136153159533398719700989485240,4009396100278750075368886149566403147255007033308919309394133856345857696632053945,3416540603383879913920990907165421007571484980507699950913408684630044875434762461,9809162813379557668365207738423880430771185112591521816798,1644360053833679191436240624004681228034372,30830500683885788332508126117273927,33330640076539952885164945654053106540201289260571507159652947258653579277918086275407,108033404142439709511769194903796060547797426175601262509663196795672054407658046765592392890257753768039171428632662788122748341333203889745566111998356,3169272794910591327533938549209,8459249431034835879963205022706061897360648495084729625407391486409292793491830315056997437155535343665127903,204326587460766885559355077007704505762394571746055939647981209938468704764952667807112549758712902936080192664981069192473025889248749920767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1713614056097380185274037579901672288490910823737420061515007177600398691843624552664987829344539793060425843832101275015443609449005596446944164454638762995679218448257913037395691366641663791600529221378808052944033404764046542047373899848529536326040264991262057123733204651787517478935579089272294177533366834829331284762784213361806168652567582133340217335754218443044832337005782099439339847384346594643827983244791190269234094350980841457225478129208658346641262272366264729108441185134694742129688004584415950977298555510206951233385252329415399581756644913458866328019768850736310101005222280479137819930260061401880306577887689872599341383278179460354292162569504033141252657336624945966373907995401654178014770189566980190407872934924110586434012926207652852108994755066883775737634217932204517161865855131743634384695311613192557130317086117958550744024584132879093552584863251988633419148982177331795485076582256842790940102043904989776602028837197169922961220308907264032142751567919151263196306387235994295253452257275344229326407478283182337513179155776970161602504748640110348348027705405345892427772089913474683695795204242783547411427325574965368414914524950383110531558900255950401285708817136093107432932394448495190906358711674616410179721582449584388302112718678764860780645573888400317170698064088624237244884249812722378380247452960924232646004910660811698361132632036369589219921006288412020841288914745084299434585598934432577980083811236988651312895606841938843055983233906945145369151629455349465688211784216704265322996161512890040737124508955915095252271127499910084004975292310337697117812565959540428930635019314763984554504545230305691095752598075621705077904334238554424826614027081383378285828851310650745096276997505024543222520047109113529689190438413847298055325509823231846573320461952602056201684485618526931411083773161352021974370032565406871231787889248417106446832527316121803095776201383965233991724750819201943709686699038221127887031561605678070913954392588383963668755497596495095248201247706777972694065089604664554624436489543297122164010165770970006728355257251343933229160858603168703235466559618031511227891718620352977836879887646905785034386711160561814072864829639182084209109888121332915370591681674309749444987438242598756826359533575357426297002721127673878356363501640618901014814067175883415809656209593428674417277016194578024572597505025781810910953864772018535023378038055513231852453019285502577043748061026921175292779918658655913135439652049710766597346724421838738169582825039032715513710012627165971985977444183932983126879083254598685466502837921287214137808265197156526114935906133357279712870642261480984298535682597592386209327055394422759567778553577919964288911571035814048912911020502708388604461644297070739365506449352731967419592442490116909302642152844798194250443881405924377746904285222908476794368098529527646997565321308204394808509988138757467607780723578705384698127737935588247827168899674610294465784677175649420942486166474784944573870271381)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [371650791369738126894286859385470999069883971624005549118281407255311830540660807840758488243496150926253601281245603744603808345,271179956122054274811332581657615802974,231295732262874978063462158256239452767,2814859607345034342104000622520375800079046,850780496270947030184113091622970377538553910440664842034571485896,2814896166957044781165346664106196923917063,29856974723800044570458016686973707,107670341809546853618302233613796605289538512444531212737061658,29856964820279730287400418961564448,1412918410965138378109430670095694985932200525997810485,271177440786321753299694849295800607616,233962301564954213651421284744609407873,26773998929515800940641452321514399,271180036964486970131641859677476365216,1032591779732503129868845521777556576504006417854428820374645747609895329646917701744054014772799506326437,5239113378660911505415688725414,4650379954429138379477438730434506531115567766989925455591878431423796384777678247021015079491845867634271935710288257969,2308641084982070737509490293349774592844722,147926448130175355678744903356125142996783929621845576334116824585147122024390058810722606829479404467,1032591779732535725428588721069791744257564392251855765569372422534513762628918763305716568693436768691125,3479995104866683654634495443661069711155871568836559955445013833112277202409283286581030356379692129928250319548855745660709148748902115447377132012947003933708322458412031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 52371134701890113336868998716274807643033397159660862455872081893077509054352380739324456122633436530386693130482545102613206934968982905306601397502837649591997551832581240310311784556922068649163984599378388223523202605419627509804611030867080996394525922464948504404144492876486287278153739940320276839059892744064051592326410627949560979530706033384281641084824431112420090018474272677251560254501666162303848994155892181242990874908587893001407771821782913006578104858434313371123413589636761584574297546704307005595844019096974642297885002168481286623457777234339618660929211970804892531238374938584762989584382900183900873771641475932975279355706428521659368652222034137988491010697566977069040839401034485373165814940020378466228911071958495082114873730612633773900943143047534832209591976203379115638499043894509605215360882957339870401568010312393427566877545627548005563260910763697934310221781215423271424462313621247948607044659196412324733113166761405512265518773869436627250615129764710930722746614908809515135361143217894066672387797018401275325259698310333243231709549893861234031269689366177077709023594401317079818102863779050437005447051328851144170729414911945704186551503043439133788583159805567420738246824377265598850068024876044959605288883631032523223134037527899354038076400319863368358978787690944829245120629457858051704977642522098064442351188714295802305641289827601820764970770444083838465158615051937349331316118253057604710996592027870023476810808907718219316229331063265220552007620812830198245376173415355719598681917552947556580796255975758282438943270133861948753882429864820065400622062070833549039768724576619172957477656608401802621485839598467027936798033306917960948607248181865275874170975569429389735316862065201452975498118804268515823470328313505740803496566805250813912677923470350422745564850800654478870426927508107937594138860893619350730368742052766731855278262153640370980928462963649677409177457903071237015612887728169741490017135687891061427193098186708748889079810473593590312734918379796441760000590477256038488855195328204987723583755656407625544953356720344137628235162040034196743849651440228742895729962009066834753555749247529303903563970302382919284349905279460451964914520208969314455977504847873820733325440281033696878368237888765628325745907656945463123245790554504821723948076587242297796258912804067214570445868393957035325188017297901275283281023628778347742070499881031955805850886758945663917112737324469397673433123324206523628190377523107349212115267566481146243687879742100634782173955488684362827525150674180600585284312033628863975768394930405289899459566910079056513346739486288971694816727841639268461135255046394373093305024102997374663885335223942276434844209608261536650662979599399868804577943170356707084777820820951740494473479269080258956770242042793509)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2923790510432951489693832591331900789171217,25962742118342052648240021454496927,3169280052597579674625787307169,301056916859746096622609572,69180182194792417586952830275481101179223342449199758285281357665839503907474757188884317522705687717,73348596419527750460585,312791155502578167189336257564610381331941195635423697906208325162896033605816555404684397718944745902616865325294763,312791155502578167189336306456457752778065985931052513220165115438740218493070656976697966085454897204773013980030124,312791155502578167189336306453473813359607266078120219731284190398137481588286570672055182224095940222697813726831789,312791155502578167189336306456458117028483278255253310619272644848535213944352979252858200800281723249326489956623534,38182514110634535135368547167895775293644715831130241032657631297286628074839862036782983576151025463888640582831,312791155502578167189336277937954448345678070497013672887978390127977702621245470346891909838943526562612603389060272,38182550829009838398290775046543814529838157323920289512913871481875374061523418804302403012452309399703033849009,312791456391248596158798053629201364372915452971483323931576449302182606337735039677876438009082165050056711377888434,37848016598387609428704194644624793238585387999645867488697379659197128259607023825188085637027341779242401520235484784207027,312791155484230178261415734363571853408080992999048121871849337033463666105326198140950517931410596528240047778014388,312791155502578167189336306455960429541656199288897130972018294598639762342273309259257502108561737707760480604497077,312791456391248596158798029184271657330240928513611552206865561537499136790565486461503378095673937515769910033228982,305989424101744008897585729634048432018414225009787705123922023106906829745992397513913036419739656609651157297531918144992552121,45367528243377589063779308536816498047498692989984444403877562162449581767748905269381608859279012058079383624402890483934404,2373971310124390039708249346681830655829190,291120647708510662520489239448689255627,2373971310124390039708249346692825772106956,291120647708517916223070978194240382162,312791155502578167189336253487553699961162279382475772343858426373614831942746239335387540444785084653803205596128467,40567315194272303165123300609860820,291120647708517916223070951805156009175,44715231907040337175779,384491654026030049419289966694219944701223989207193270271277750688414839514343,3723877190198438969452727543016,4660466868015507119539711808182975368634312008908041608965951723709039008170900324136576542363734103156173429569417749738,23853926181988661291393373482099948,34400789148326948323602013210518765,446104105512724192085255406,850780496270947030184693009000118460968403774504092543313112048887,30506011848043778176262561365501177,5618723658711729100598409020690141959479334706731220600839037131258682446243318077147738601004895955050961907297403643132,27098557114181036642074975015216381,33270079911961323682327834609991292863321103500715395379483280798790460699860190799102,9024147946090807727622075473611911299459689902508081423615,1101580559825538052688241634953925345907136494561404160,22068687843956943137421666868929795,45367528243376236193150251389828002816147945754883489882602710846193874356220715875965518099876665168906791810840518048457988,204715715834702797636837746145348461829,44461082167422359932136099688850694,5486560503535783591158812091441884316251038983,47371563053654512608523,2341300877963998888197227455792690379531532,285800165773683075890510620397005120782,291120647708510662520543282644217701647,312388295710432649035885924163542263060,89890825980938897882577792926749163330785217094934,348932491296809660466281005539713426712,67539176779648742151932817429821318936612172007623709359993407403611418366985916292349907111083681049,167497332071614554076065851949775332635,348932653486757012514218377358037034269,44542132607899221315465899057325342,20991059111330529894948297075837689943306737007834763093220194396444004308062221351985056137455748020185209300288854957335840,167496845283880544941101040687419237666,20991069220408646552825012797235980893554658210778943842551859216523941208655788190267972711698291133973008341797396470146346,204715715834702798374779566687769109806,304683694895105715256173871,116927892587787329545843521772612853030165166892344,44541984052677983956524303715149113,32534797567316195065547530953827642,6344158338535779336492828567457114079525466636111524643154311462609365001796257358770111115631423109520419397677606750613389957596451569827141756222,353584464723875827563219733036420638018,5618723658711729100598408853816154778158234519620149806342778177922391637129820425035112989893979878438418936753490601284,30830500683886526202271074499339591,625545331550394435722900541693732041318908572648122128528046680661923025895811562924142841271996082875913106054292809,249905249059174630819870845113952118093,2703807340139288344171867841872,233962301564946960096413498573700244818,28559851264043388645290593989174611,5476950207681667727348360914263,44461359549411616743750903688963417,45110396656728470197317215730115930,34400759436557670040780546606638429,82523053139768737661416255631522057032682469376377090306185056834116413604429621444767536629837825896053175592286,25963197755236404044468907309573471,2009142084206316353665429595411869469877601,1219686991570862150468904830243320515011939,29856974723800044570442618154558820,16458891953818143886143477998843836195359794533,34888131550802225155689387042219366,23773307682602680281098817367513705334549095783,35537188440981190927180290747737449,2285670255361600714470444838979653504928385116106982711300962830262333098241347965071829509482,10741033857842234868568733911252326580730938537767035381100,13143352271673199904577909376684137784065071216341958272365,13462141313365143617471599815054015888952075427289453176174,6344161390467620840459424334961252691395493645743211625127570530303032333618375795545556402591359571133461676035601417859161024467484226763087783280,5513692540992914583090241201996832188308721252102432851432538635674993,2060145019191591904061881329010,119759787833843151785595664995116615667454627499158951107711624619406370767675329271913504372214375796,38182514092714936659761834643585952795457856349640169743768514122819274706918834719670625705650052126218555336054,28559851264043388645262002928756090,862308669800410157761308125926178496529820657249761744127663613310,122074745670306195454628484747535854321894999442595235554160491752845763315246775761330961212300800528387320586248860437688086851769952478592,25962742186043669632255315518956932,9456006026617632002532508992797327201161815431,191832214977065573252540195092024044698482881176970,348930787247542048227791371861170955659,14467462408212801970940777502135403472540979353456200005990391398598288782,426761587546799704031470992,35420883234627208652178,271179956122053063819099328404272194964,271844407573464186166708255270979118486,167497575985475619003102206428257199511,957920064176400335405481119195236617869462341480293784,1023782637246374174374468139226923248000974142375568795,249905167909731594174005870573228041628,271180037271498519054347108591663326621,44217762628805878349397486129554846,282480259840127418054408643319870989730,20445936680997507036857542363850147,1078526229299912605267593907939492153674165863103537593969649366705574,200727545178449032575235703445299701159,43893095500583696027479491173655976,364888988044835015278616128166884976041,30506011848043777960050192268567978,2911754666534079754208972744107,4398205880904305751853776258691916255892086057454794708259377602900970403545332389006252152605122957524422450622634567089,3179240392720226253803887207860,15174167055802160038120375811270628628761198387830935291787258850512852201548457895094976463359510483505937415064868519992055733988468152,233962301564917944548541147568424265147,312791155502578167189336302382386467901525515988529264966439263920427589488549079877377497687208145426447640903656893,103856217867581424522463737713902342651320371877544287969551809,11539962343645349102114318458173869384658177838646043487113508077758930986115870913913648091316456839904323993222693513597043309923116483,949372168452239588975814923234460190288544580079557827876107353805073392067921741804685665732,271177440786321753299694869087009908165,341258444614200919314232775647920908999312860864685510,774433763484816997126311909831495568407179868238499933295090250536675001096724191980606121392470997257925898267878376913511335832469441479812561,774433390934532284680776525774409087458104291664750086891057824683623057059051988616823108825757530230351630132650715638455928597858287712576979,27098557114181479363932744042620373,1916619174420104935158142454934804745954774,217344401029119190113801023138891287147401331306025210634809871431300646936427484159419863,41945280904157293627733153740465625,271180037271498519054347108594079245786,171958756330814237655899843331786974472544761678955735285666062318649747202286318792274369579911984051135252433894412292402030044,3228691499240032483407235753439,30506011845625926320794541882090976,289791501119667565757524818067067643362,460480212587961207394884549542858438821875872504409946806192876050672696862180,11196291815866810011968004041531986138970039781,45037000258981111893674297016320540952264771545720087671484347765027185083405085769133088630549705583464350974669654272878054,63711154202175122983316167087443417964839744902455797866365286113486162437869522921288447330419484137,233962301564954213651403263748223280618,670530382166984760293460505451460148013146812345394674,221877013426262250177481345665405686018052825802321333623207363788623372703954614433447003861829861396870813555837550650154735092226592175138946762846844556053606159424623667684863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3725578587170937712219527079343144427765842939179738010155751770220552132344355746211163671073989392311357501708693884822031310980510927077714252194647119829217491379335496661421120881299888322748526731983799542774215139847234652610372883083750072365517698720875996240493952132018945122933962549410502070352754079094174629615698480656711543475774946351135120235520676315370802093583449719868071502691092171028939921725557194416210955272987800876279247779105152922834799237150016721549723645671948423223358877112090625098453561917813833118251545972484335598830588288904922627165182844387689032411958504036303557509734491161522780000289962774424290614705663665979646924425894301480627902537227855748993682439613981490093328295076952221712067554932907519745606144813131074376359526120566843858871541026691027005655722035773751788670277706346332043939276780392909330614281089831732177645394693970954067657495553679536304406616383974421460662584120307603269441560829553193837803054978793302834468983979879966339952752358651575396941787911620900117383046768816301606128792208178513496818256594925046953676560914006705744462050472367667904330534163281855935044741239183557837802972270328434517804891673101661782009469399428810333466894266242114707303446101572361059942554858105913219895658536997614484737863423996628925972626273359158839178458788585726849749376733492862567350898152491895345096321444306193070977367709043969940350845157778235820000047329038851786525794098892379710542085286532583875189375723449349060302849102383812595230450659075104055428655662680368998058610984217273996956211444600946192561260098494973242727304844606350068609914969053521166729398300395810732073913608110115750840110387324532352975048507906968153149708445057466161336243263149656298616463410309250060049969827335857233652380900994042364816955937369985107726810383452300614507240322608870315260501131800120465583670135727503928557929960308225292021858943356234326748134763554549515841568606870509641439956152799603122846037892042855412853106800153894009616665050526764792908571487767783581681221663737827646483077239593154136523551008771009239661935253143015244119287657328883620771577848418500214495222836157565868300494635581927488299015351461595984807596669074482608398200375990289255586888603089618591937257074109719348871054367891211480280864772819875897291881738174083179674730071981755465716122259373438720627322959241252741834543287149919741043015812434199052959051855235112710165750584671815412043274808194347024095280652701481149920773698731250388753920535378902325172805716163421162459366436457823283132574092926652350690319185686401719400781340332297524879448189609939583225593360495238074470861285610307445361531254268471912478660941038749244018883572604304642063660124018210689677554268020787495137810528851135145831035877382027007847337985815155439119915462253193025073583112683195255002796049523253328584419432713280827000969175266696504350645943457125778998770134693061284398385439646705488510462611048033467313262669635947335733664584341903096385515196217575263989582646357262086518811878204756061911983644936712701175699276166914734296392777908534170525921310459708057939954178397025255499668769254979217003048246837643304761665582796016947284999813238288239463371611617212627833169093844019030955096883479636171455563912716930837292596527452991141726100892001430667879864121573665777963617543989326589793707196618502438249818001178096176176261891591249208364165314155874810699386861872912080469959156170796)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [100625282376975095561206984605380154038160022135702378663412333305561722771407180440798002158520870448,2015865205591647052364411136091317628068429446899275917414993097274631425255122484,4660951427333366291456430367220947543366521767220455616132620249381985496731169597581501389182222875580540525,674824894121068360189468426327237842703516379879421808181305286073448799014160324963107653575159876868850020877870704,447606166437992490392351740450328299844841674001001433064397710963,212686783750385253642010752775200614006,115932065653996859318347995410539586356308604967330992389344793717424001038811518899248370999960544891,3169243775968500065764688537213,289791906777763158809924318839562708607,38182514108394790393190728035880593269900453566084773348523545789755372174437496728000390753364477822129441711874,233962301564954213651403263748224853765,233962301555014424234150003593870059270,312791155502578167189336306456457752778065985931052513221169451716402087415284383284411192712031274075887259502094087,2177945404801116462586411520497713007830793,3723877189607836898926196860682,25962742157029450015573799938828043,33270065080623018637022959848692080227084781201012316247744169532655783523714866784014,371650791369738126894286886262407905170939933095473485002478824840349236555096501354493461806053795847011583395870291008138880784,356243407552692432836389369606797600530,200728275761249002707384825279825782548,8190643958062047284141995540730335477333029005323231405847,233962301564917944548541147577282635544,25962752060549764190503218990458650,290370052970161854091564477485846026588871671232440092,7405826668990339655455143555888901741899178205972399236894,233962301555014424086594065402703128351,986041800329973692275126895790998863868313787034499202425096990011658456584640302934457231136,2341300876746955265890076960502016124561186,244591987919674398055284643812219463461,38182532481020910477718667238579620772848866997942787365490706210688721641285349115770544609239464227263484110668,21371373725824522494926580266962631133649178872356023410763487682337571782849751787343,244587769029896223481666828128941942609,244591987771101040273813874835413444434,33103358709663842742498945082861395,25962742157029449979516414812235604,2562386379444561659756110475047894905472908645330417410592035961482864200096365750865422838692361976124933001065036621654,27098557082746899278730761104467799,19179936787628131849945288577248212249136768856,29856964820279729855037263354242905,1408567221470268363713488955137533802392174154329964463135318102477148209286409025330865461896704836896139739066421775276512051364697448747476827,92085710267900554552215074307901727699781731493727,25963197756447100751516811624720343,4660953671999622861049641996896926363873152709709812910826496010978045442167791337681201836461770927425824729,281811183622982011441178835392545433562,167498630591542007573440535197550258139,281811021314183953288357282199721191392,312791306084523298633471322018444253371177918447147314098099571011877936289117926820989292295657276945423671274612731,11240517577365548072279214428800039699049883647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 200940191184211537071339870331896676410355564156267819575924548914635767361675944126300117472618536084585809564229597315091164106611599245461023383206152685998277129258578351653530471560782265291762572954437885143196521187950885281954298570088220432758190170521069466084178697371845488779599299176548958666998805998400145863321767971995073594030506736371221262323112525387880770588472897771944292307759526004403161998614514962869611510687003729282640405324738156773090750152494764292280982886378730329402470951155521392118795512775387255215854233078310607172995425318264609531994368712194788269167904939865671536768999024841292908240974816437868982215889748244875412378015578048494253045648408746950403566107923209048077623306537455670143860129961650978933638934341074914680547274724111093866130037651497239636225590367391034240247025134584572146639835718005408131102678665537214104019232258350661648785926373880404379013744104008543514469448493327240694060657218174044986584413548380733714079373267567476529673765237383695628947513866818829030436528256866854188878105566645716838345798475314011004229224207720061603708096087164053656745193134123787474311594825357657491442208043030971243673203748173040475238053650527605764265048446186532917489051901376122802187281801689901079250088022460209431951915137315831062555998810960006128944250144560720400733078631486179368859696622669427040186455947898219033593380230743000372212323592885443529424629596007622475737220157537138550522971831423655533637910468043740722353983588319298195034587067470265223923488902936361167429693117949276453064295356383532344303233009269834157095204346537746289603024269008462769172820561168192690010224742924979694178525166155613913125438844079750989935194884814502585605246981368280848678072582076913544103500875668036519360068277789528419028330190836738422781625908551572407954647409617535693533716076532358419313643364577359078282617186127687496904718955712769192023167831303115433537055715202164306494456034714914704175159584964141232676474813219730132985166239556956792340267535575543859419547617695175309560411776681528238151177619955451846966687680449257907285061647466299568862125654032386936780074256616201139886785670421086013400867326933036897447590626911080239976485827662780010596313394068662594026987754950738595828820135832388412483319445337389183738105869290591331961321342676931467677671876323482726294697671795512269559845453770830410342274557524712159021103078943644262488446615793073721057213812352459560886295882957887452520583729850008135790661191711340264881246299518263299686234891357210131828052246225406919930021979565578441287897292029431549945892686259610344150733965570084662524099942645148486783649332013022381407473484322375581987223830925288802449823148264306131548159101047930550644778302835332016253755699546451812583358010824830124961579702975208577852372076531256047167280240672643852642962591537621315231177159799041502123930827909181470224913829761753)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [244591987919674398055284696590656645151,289786876145964189709578563828674341043,26611719851690145459447255248677067,25962603507745049944881226211436757,32453915510861569230414072198473961,353584464723875827563219691251489122540,244591987919674398055284683396248676590,3307929335227231365466130163952,29856964820279139865489271227328753,200727545634010967032489831789606676723,233962301555033768375591555938642798836,289786876145964189709578539635391998199,107068867971633122527343318207066830716197906067531992282540305,5527941436435236220493318679703561060153442673645369660501798263021950199229766420501866703264136822258935381080611596567,568964071289016462530473876574331831527484461634498646341125001340093437764622966025537333552460391885219,29856964820279139937562258696481188,2608810269265688781118967317744457423132746733817864549264316566679858344934615461,44284745763424764099883607176386611808112094653912200159868268442484648359,30830530399281401442425111318014376,44284745763424764099883607176386649922396051438782012837040393866110740906,244587769029901062874726464548796541355,25802798119166799050056362866322655157545023340128986266738719453488811524803269241262,180786690887019920381739585985157638575,2177973983284185192088931761632634967271856,5516518345920857878089835915700,80356661767205336419247791762621884832238187176470805066394038,329668746621658110168007028431920736696,204715715884220399208252957143729351098,233962301555014422905876326294680807867,289791501119667565757524826864502843837,35374374528327423139978554136734142,2285670255361600714470444838979653504928385116106982711302292058258118014114251772132109855167,148872563039990108965068215007603052634628189663164530379244012707743606941546103726502414918931923647905001658960589303788567467277412313536,2221528797427796945896215346076442461743554,26611551483382321892399853842049478,265859879706664532434231938141869582792,25962682697221200165817739172129226,10544838505995675841324780566001187306464323239841277159884,281811264772426257750606972362654230990,2341300879343272075559443289185064362355151,291120647708510662520489259239898556881,2532102240136878155544662506796665065938612981764858330993183494053858498268433490905681759255318453332684217677009725951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7160566680772161831678771897426529142471539815345549415253546006053304912617462483984147861049564869953855488736543224305503991259215298073551727545544063776881735876466536753503306842263143586830722675516588262314706187723442786554917961055171085122185756347173028962502873157994128106760578069909926841323942430744736281304913712312686231984435591310093229287097286917900874828495393211295011210428225621996982627823106461190963497291218500769856588733359137283339563169874761838339103542124846193665084047418089126520630557846273347799368729761498036716669050514367789073041804263388754064352191878430442046127012808527561071914389163724784937110510733167360673964653658183604013948615760298604489639415011472892617210362136158538082844595232009960127586646207186403083592940267473974215728664595845398615787933536368542901690186410925654394975394639599936962322617996161792188221007596955335402319122101528554024740049283194930006468026164406036226123890889631561243816232722740555663105682858379906599538139509585582726386064139056185185128313563846194543293032509750807702518322124512726142992349612993255319887618880526647272161647940327067671061618627449929254682246556468825798846810642964787581723430885196046155453707825380390463036413705874348181551209763114012911208191867677907960487724500564436925440474705359844315546283894534100033203917487311162302886278730872953745889598734837041187813191743057093199333424865248013688471196815987790317720402061856700752400832845157290616421428361394789668614210342643832253341774302862868954693696536688597482326208915746002044975911785469260000318090270003005612151362224686001037633720517523741541517372967425442659665520823532856517985780857351471054272264613179008883613623863280528418595631351967947013185735644179702994646366220341623119086551208813788441324805806735944669285273449242132132350435908329053790251814220200624991653505000816856951325413004541111531423239880488385499900977815269643983694180379754966316688269775954259467059428670404949723704211002936478802255310541030116366787075055519709620605511507213463363092445576614743960264957319009035474062329468383313139734798881618240040697576000220305843897677607356251673597816502608322899933955514671984627068238103236062515040386565294381714252875462009842052545498963758240929350462445940791560806718389491972014336846920759188379876621153239787717005442049356715102064056090031610126199494403488055887047453551575021376058189464590314652361450359224966221295581203200435104619072334522847129577095466296511426905806265521351305886291379587062879497769354859624494198422381691265976775299066229065242621278273148123118527184079519998021338135355681218589195506111425758590835505063632983547894580335409330475186422882299398678078555253248450052192111517973870909035903192461623919389151085192147371112507876409153731394003673900522729790097512227241406877750961416794210338607809616981508312990136403216904489022984238495697620169154334269767355904385326628810372429420129041589306438454624)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29856974740725743986936139547650674,674797538627348171446938172792030094262722324743192174257394470915267229136999772134595397006617682674947355958160049,36030112684213974732954450944407451078726973966393945446444423670405715921199954183850547869543092380677550851989723240573618,4660951429520950800902337765710858816912359210629412729040084328789403987108555728017310685068199899286317747,94535416946562968319981421810964516603986982983813067628992460267087812572117486003474818247435247713450964359813136581847644122593259268867,963206171469153015110160453246057881693054688068431649720399468058457820204544979181170578442486948309858,4660951427333366291456430306482889220824403175202197081123176751559811335102605732409410455982932579244420035,21905774882800077508576728863321041,30505942512518736718875538816248787,3169263123504034410500541164500,271180036964486971459933571157525801941,568963797281905064875052527646837063088916403222924448379294037055641032117017296483066729874166623874047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 632991786365562784628682146164470528838515857716226155582965793906470550244735972934029159495342335451081837170726185744411010662998716314249866600647049777716414417437424529260666502546389299491589929035531148831429207786110418334313202907456297557976031340564943347991145262307404183337656117299200638464206423819429317195586132213810303211595837775513954742006270486423172788808360040053542007777054221336881480147016918059062418018938683684808868375957003383557917938437587734803100725910726779927274423429787351695212100767349037723679113092405318808313990596453462267151015340484447693015292399093777203176579518334198891443858056747657144852175477053038750277569594749977207680044225209500451547495464289747789579354277589701172697701274990570727357488162662202455858466827824372174308388741027441622353698340111839913509362775037961429456399500004432739595494740924517463456750709870390034991475068997361030218464744864198845791707367307777802878883756314271137206624473001185707064077449172310896414665316675432265690634381233468163966195924572364546281383513313849700978019477605064809407177471387414572469502077415025660115593413342060936628019112672229868539444405322924838668572901793975184895224387273223297141806318109081713032979434813652919454913168472453123116029898688914021808709404654804201390293778197608723129795567312211317626833840379892603159252411424297362007164202471905257642578831666949385369718487039030825572900029114652078089743749131641670474323591800193664797089971733970481191512838915144819906258164638181432326000647274884716945764007932199892509361169652937442707320566769560067014946618010753118203123708919803572301673933672027113408458045555603663345404296757315214480150609721303494839763760846800425112464176538475544284144105721269634283689746906204610861226070016986952369778403806000474458790423609640469023469120336592591472179913408209437250306906181859243712762612398861862254345969426890383639337163580891270058048427128959596574412846331240262014183825433241993966891958050053474198348261629176328446412353976089456348952016034017992444992677290737054800887588923525785572846167545507687184353935012679859849738352555650309490050603671174722562218936453708496523644842946101920203756354449859163374406649005472481840121160628396831366798570502437273209206948392427508200447927243668666136684020941798159039015422235587940040830806357246773431358367084444593343634455571207756607519774002762692502658667977790062251086684487810685003763682963193970006463815993125510781525796541224794924475234401188863281048380773815649087345679196542054964075878767143039395918085165988277087608782063709985790904873136530249309121962137212484489606159932816513387126000194366356719596136467970014484268118122403348246671457269891466669346805715819079182320244)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [23550953588049850164918197493755388321010625536,5124467356060794505785932201166237635751635065560946328814593374869205823729924762487895171609324661163922939076770114566,281811183622982011441178769421579332615,568963797415428700546284249487642443600224267418978170424052654692852284809387501089031810295790307486728,44542132607899664037323668086565897,38182514128555774149139167673087325464090456812550683856178054671271437983642301063908794528268040780606016171020,34400779243598298606864944455756814,4660951427333366291475331017906342392373826039335618331013595684149341633519249204435043336288261683592408079,7716738483852169672025054631319820729435827224,200602340649638467309850074452056441200032125430812,5405852754324312023911573141648753665614172674412270561508124194679837,5405852754324312023911573141648760976773797683522604940925900762295327,4035078225666242192098490074608747908446318493721566130942540607696865433141469236822604690909131197684020460278310349856,2743953286622787897270529654196563355006359775721615794798993858560306489021282313857010963167699925787827619491037162529,492563259969041624688623369784041610599051733128300579753868179016566560296987769463369925109449323672080593855818786,492563259969023705090147714185638172417763488003120850783026401265285841191393268717023173584299177381203023969233955,492563259969023705090147710111566341195247996602490551854067547688084225885538964297435594932843130060529062994095140,60127351070437464000262171644478313134185546392861797846954524637238802886489978098497694812725195883186692926501,29857420399139886651762124353088550,3169272790188116745079097404455,22478465324013878454440178927178247004212099282711476590993357689326030758062344715116635804517518895709198223110549767564328,33055360824657856037670830691194875090197938465803951432374948963666355544472952824006181470851880797235974135472254789725225,33055360824657856037670830691194875090197938428748672410332076327430920456535029801643099402941320568808397019585666273618986,33055360824657856037670830691194875090197938465803951432401915492351735469091788458969931330927537872601977242272811794410539,22478465324013878454440178927178247004212099282711476590993357689326030758062344715116635804517518895709198223114948887817260,33055360824657856037670823855802724337026127896235654503056159288724234324208727298666618595137738682150703751047642030910509,492563259969023705090147714185638172417763488003120862301558302513728136276177546618476708463450236816262067409497134,33055360824657856037670830691995898748166837802634637231566926730945506445982686461776919099481553472807015774063432214621232,4035078225666242192098490074706530608785638231500489878840576771168080787454996432520810662097146552047176280155233561649,492563259969023705090147710111566219748791315466229485482801980410791348944305045346195809754687637289588655042702386,33055360824659058601567868070859993698207317989543509656861138328145621851573373124545140463361546688374743202634844122229811,492563259969023705090147685667134685889817843435175757174714203305429334469517677043110241799405337241247501456092212,2743953286622787897270529654196563355006359775721615794798993858560306487559646828487475457380870770530276598388428483637,3307908781126934531351048039478,3307929335227231365467203906616,25962742157029449907472015451139129,669741501052793603087434263608826733374522,4035078225666242192098490074706530608785638236023839395795991289421678966880058763481247252227279283721974483412968385595,1366734840804053956537292051786639048027196,29856964820279729855037263085743165,4035078225666242192098490074608749400658928030853109425089363781628975426243765843988671263442356099410797410945155050558,28559851264039846546127481236925503,22478465324013878454440178927178247004212099282711476590993357689326030758062344715116635804517518895709198223110549499128896,4287251065323166859057075931347449737138148562831468737510509335283289788666113672886189914613461804551437959703151356993,492563259969023705090147685667134685889817842883009071384251819137587734767607613085492332071257350286385963107200066,568963797281905064875052527646837063088916403222924448379294037055641032117017301319508112302604074200131,289791419692917496797961727574533385284,30493768945595642716732152037075595862131506063653386374819724332028200976802619783279733387004879431281181362708545603218501,28559851264043388645290591843036230,23417018429817574859929215950000493104684182599,200727545178449032575217684648743709768,120366430704342491732803576146362165999550022519138434136327636745274128674055493581712457,33103031852387927499872723498970186,3479275619725248328994404160306048305324993612,379773847114232701678208010368790884827480450554352772208089314160901263432323820110039215741278941139973779074656427125011229773,19536009023158488125862397226404301353062796192027112346263183149737975083786303731434852603975413596598355168749497608970651077728906318,18173175324425448672381020514197050725419159971071344872829692420441148038210962697176907994295826448500455763497674813566395571559836751,1287211731688925273599216377685689891085294655686061136,63711254351023799917471202168318435303257351674802803044378282121691322678847522604589084190790921297,1311048304849870184152698322070302665949215852729382987157178418834552453818911864925944103577734063819319717590401442866224001026222101859773522,829308994003677336690081564443520875745176039920262672053570670429658882489286095711407235570339977579731109611308518966033029557794579639544915,171944240902132368617369257218937231737325946573481990128823010556292506016407351724959162829187602160173307991506564364808600020102252964948,8791673226683837800907267880661999837863797545784479023495515631374587796756766166446979330558865989249616082575285641019175767166565502029108718678,82376085708138227562190969513204460448910464279620293703956578244077044617147783708110393220354581011026100366424,6861689874350446572823591956347813721990578473229461475487719148137562,4035078225666242192098489240206219426219465780785917000485103618730626892566155940047110364022753555418886159292851924059,12677760970163748110652309704244770722722909933247838628956,101234008057089518638925972222109481902487309560578939459664388480182969188670955950264232446252481981791358654099434305693350595955976678493,65538374795083787319865469018994513985981983346534192014479831344228087232131104694261647180652486560697864858718,8791673226683837800907267880661999837863797545784479023495515631374587796756766166443688321444223577164860123861682456811364165655851660562583891039,1921983935365441807631302846595244159511649,29171657008015145518828321421010053782474696697724823936250426741479389418276701553111559507574595283169897789919016570170468,362233777773610000429938653224065444965,3722383904491655605069842777963329573014099861285813766457485880374536252051234868569713353408049447625836938269198232679,454392566466266553353252292231851754518322736973365938288267319381657257330456670869097922988013458729212063804140649,29171657008015145518828321421010053782474696697724823936250426741479389418276701553111559507574595283169897789938807779470442,5124467356060794516984655912055258688538846468403167719422820861042453498229870267306854527510129388068310405434805693547,2994131061846325680896663391269899552866918506864469085775141164413448045395881069,1666420270920666530107021233375313792705965680397236188771454303638338227436040876406613650544,44284745763430790362760842665220141576691592402228726440719125260656880753,4125860447942735072203580982999478794653222213000718520065493475700247576102998810071303160360386043320438931167977254002,4287251065323166859057075931347458689563576912421131726187917091560044778751158939559974145695220122129752994435576212600,29856964820279730287382827313310842,24989711411647998040291584386444412,46359788023468533361747570334565790394130070098454715099021419822589394762138554897928961278574877755747864345550852223773825,30506011840787714231105397662067845,3179176318177092119632185830550,287712548676627520793768476910915058736817500786015112485631984335806415321590156845040065538602431710958836523203574154127322399,5890273409659785546881463111663406101580834491086822119731943160579622296985850395198896276016795308452326844,395289557171692754133309489536812185464217807388433377353838544428013495566978313525266683867703886220153141302767089,8791822613929111451566066157919845757547707343954511948178470011481877104043885931825446623580784371498556992084097999050723616443971452410196504063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2364802065598614353551979462624658147978021394108704420924704457053204157841155100806117581717355572482524399362079342143553752613999542383570111465185949953299642841155095406781779448722432195159894553476525841461363867554290899257222361215285178346924366072849714237594529995309289368761214642299088049481422580613059010657700920866897480718960266517533680877385377942242536653882256179109137652112914176787057452456906189807148215181552898610803261889126624411990109685056825239483864422503038536900331726025202645474994328476726477591388490765668002818093993998508023123543899790593735256539742953407730115014232969005476490371920410807094443223391091437064729326010534137035303145566867389175147225888176442914684698085101666305660299142134069007349600171675354305677843954459582413341564502147484140520302532096414836104278929110890076838594387936737934211096223219977141268693903392871201792559826765606282815775842280962199455152606297604772920492961915227048173010362972919929097414840177663627888501715675178279248627320117446409562652823743715516044308979316530288058236145394666766711835316989502722678621435033103994631729749353252515496321405514784106169263084557619084575570825303564474141929609120466942644178642835505164741292403508526910851777279497932393026410881944903137546457903804220346792932514090482789468469471519026082832938232407683051615603255935035442234896340938953142953083609791969302337317544735024164564085198730021848294755573172920631080815148144615166232117461803002715675463811224171362365884497151954554950701005546650707822892933304759703484727828193388344257819114162768166809252658446216846846308185101187615861654755143587445882608626947812970905852680808706626358784908652441055734700910971833403411692749038765420183254982583706875253201869723297486078838683879036562783002343030383974716859981404759798351396472844459852325964897896569313285187539252112746802461635393177176780677863358376137429335931983565615253642957417727987233096216768584822173946571423228777899996547040412067384502054149332072341434583234241152266265558785555608138461172416672841378741898573718738725003044450969618775742169755633565132543494554921344844824360303412885783438277450093727704588112884714834205812014979622367248207003796045340079781782256890074966584264073696846754730263884456585829845519011999693238994130043401811539622497141975076840668147073857539662573962582815074081815540991904853652832232445521124239568030022140140299776014777938757597208973692291195120243759100333025049713034064245585642143320753518445358849701869701638549380120299656079313482690141748271658827019605253678595821362988819208228401833454477809029297299096193239979510023502977599772567774242407047981701517329856695828909362317572903032461658025455668445683425366069750775478478175296621091733005445225671538927534308890074174754292447350925183335717923964049508111039068012733829661070725812109435707286621936210230480052076132371152823621940920676710237787938282342617137904177843512166661369186525980961355331940764866173000618391500650466851202576767906896479500406886005078170096058883365538449766957858098319963346943420287277729755267055176481009462857274776326)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [48253119771935150651038756046974128908417554132653896277673620249758598214062792826699273506535094769224547151371,48253119771935150651038756046974128908417554132653896277673620249758598214062792826699273506535094769222131232593,26527433132854151123020660188912360723847799655032831919772678566181137324541544190868858959350892651285744846339999984103272,4023368305862917121839237831331909683004238356853196274721213495189944868233457969397444490629008131949469848392351622814532286966328438656314243830725698322986178288136191]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10797693659216543694239870094081349007042407757089936637142696423919946061604861563345190422947640098152883492953712051946078872713446916212858448832089432392628079164548137794297639118078436965276397797612632117470436058166041210362654093018937000216238191716453471982229002889491970220515328794291874932028251651182694655896789898774575237433665185446625110121837049883918230046970478733959032957627437868426754405582431511532708733075050117412870144612646785046677705846130447121406849994074012405262216729749211072951140110281321219399312107337775346439238782674341237371446977430712317657033558582169964225268012582286053319409837804164691923536441958707287425136389825082159034156353421896239668489286651549625032854390272391547409410559664313772531039559987515387424439415267228392531690647339341168288094602814063276347528271598195318917787149602523023422519976846509253752899814694182885884897537813717818805899117870348596949439353702733607597229144621046020366123241038414386646936636498651534095989278860311968382170490200893874431776512819483204793597071645921918550892020054716486599723613809916015876035353113493896865519880781247235169585221663245956865293520680079114799859272585826391344681464373076920691087305505081312436852382580043777981037239659416371850463834270211344311491773312203953931133832660413345087241190266754531357336074057759442659142070215131603798483201436117274129710138433026116493510562803227161084169051692577010297039693304016965355744486091178801628267014406422451958120369450673748537386431361794673581733091343943354299239692321089599481903441043116219512600724116994429088687425649366622152124520867282010469484140358302503490438235818511740196653458772460089249835711881769813108964348434649178846834848849021920258468007160582689864874079809229828220666662043151692888215527511378341950526228867778166455003619493483033745030875569137147297515516895769269461381314276168435096599723374680378064934289419056268811402193492507498250274828396646099357567490056421496871764782042068510735022735996948862571444403466165852093428652138649993946678905438687514718410135007969117121235197596518774909644752396799292815857196553338014993551694128553854525849118636230838308402548692114318807693634040179182097878698920441520476687641424474057529347556273535950527685018327130012674848687999277808740292735248741050080647035585518375347644793154497739009071543943524666149613642421891028810092193953165204790013803466782588486109425706061021452596672441953414262464906391092442186505435279877727142261031686263807012448983125922083413338792639731342201052999699171415233802891533411199828854937566642554983175254643087270183054920917547247347238639252424911514626957067544208655318109472348977497068)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [41967686755437383603682398221024078711716958381585736911211070103103156334,24345796449998054305694669679856091374031288916291035576765176686947250797740356448369,188904127192401492996079487970615983670563031855331,87771913553175114793799267883053512886593755888864487973930135314691546886499530451833734533472170215,2562385145877120345615042989136880803592954077353815843255232121589727963318757986873519321048483757951565914444964933864,44461527909256959555468289969860841,26532010388491119320396766464340354575520220277037921655349940210066325324229850181872,397747367876048603838525686,3318907361040576137936105407337858967650083331156247592577695355915060061110969611098768098667784717747845356064027554046,47597584009884234766904125034746057556183972476927477771514866899021476104,49455573574313165812732359876302763337643196152988785394693841873333753060483846094698342782379081944218384576781,85175121911993519024006244886611670255060594726381063768584462,69453621983522517398739486886515116153257380570617510173465245640957946073838326449819623458338877715,5497680695676405260458288210000066034212008245327159139578909049655441801445153627864824556504481087406727628206853173524,81921826238578636355076554566622764381944262195715748874889668138450860050701600459406879476804527962501178044694,671129303051546349681292287049154203273776008470334738415963096970069406199992434894805473149993204386033947981754647,287712548676643528760681193761141597299178090135987877799765950978092830864724838923706509722206927542296002408960730735451418908,1408686131118241389768320187346330080802595482246314995217195558151459901666421592112324673864203472515733119669358003561821798248736,26692908894298429431477520889884980,610780551617688743143588839722338544248202392595812141347117393123750881978175538079606023237226165905069968449450440,49455573574313165812732374299283740320029944479297125980021754415062701430840081520213448433886127869403265610203,405140058720773454337903610259732339963626983294891589423878354937427532242656768283593169885823327640485351397634534,218678370103756519475385272819151090154,3318907361040576137936106408622525760135662467197558145991856063371816903182246141272610243939397720296293241044137521650,1003102761888304604516559902360863589707307054216681599862356356858941212644841361880652234483387283954771163811512362464329591640290995917140479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 57840245463823577582931075156909708393634289923850396235474418710889729078582742139796332303281253298362286426708638871071607587877833317136848298644310158083364694882761620669424904423783990611741795116416933824264239009651954074060201320702060856401464611453886878338975713071843271260369845927328596123314461874142031585039034819302053477645937126181438177188685691968879362174975593028997323534310911725348644615125724046970519675753011237231831770263824102171416239871804715365734283823356980702451726809047555364918816559587364545071687491089340836365241472060762026503388614249731727501526358092619824414384201300774584350705863745772682996227655445411602449723441045536147811290283527341003126490097851256747319014108749477408197943752898090411597315268081557258772213209151537488742495182228199322208516649597970440110616107572831883478058974571827992648575896520999484947196052078715458442052669499691226016320500998093756587644665695171441829542732523474778474121103430127236325425485050393754845635056228114937871943781433857505506572656578054865968246986655644126615296767975126028231731542728805014637950333315279840329002088672756431889528860172550193774048276036222678657689232188533448119599650329009534849251270272256137040137103542756419938797039694528620662397590675936996421517050300693688616418886234718335076846450874892928768554815685792022812263569098323073368464598332488955443449382073543352080295030607014944894200344116127173589100711469637226407291297125994879462794296629184691654372668492735627417168043953516482015953134962050917148650189650107503539348167479480092232883481599555899020481338283952885852027964168326607863885501638360789035563932495537073970827453757088558657684529674355521176323211866724521349359568029769895527261080054679186255221307446619594720569264890999656062071851262627171276857304160051644924275389798000194840083818521555385471881944118531748836702966245567066482434635713665304319055433105181352772388031563936470190356975787290049045316168224886082037599151464766250932123398437314888708467140135496806133102183240056437827165267050306577016764023684272156713806604569918991560500230152806455421924924389140138209937063343862779597880667476306225060920911243169494467287441116142234803153081185964320092736705143068577067273175257207831595922817733999203955013412132038349431558981278772420245988189883926252712210560964248540103431436998748885064662705999937784540552751417302014383012031704043656989539517025893752300618052446959190053853996243762361152315361746437529279178182402727257728708471375746206617793006800078081567504540252914533171435973878811600605605292343157660782849573192581250004526294140760572412322015215812882754518582983653984486043747236829830581378481263199740248239778167087407527925530951478751442787153102527832268616625350050710021744705680198192)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [89959164277958126718171770110171134251946925319757700410355905921101499885698906375057247710495224488,289791906777763158809924283651164091049,24831582252296711324413440486940069728706300679395444852309246884112861258603843302060,38182514092714936659611077070707828496992075194089786882162252353701071312872058572970584006321274395288647348910,29856905399157844589162622336021167,291097155236839751085765901512177769176459663913496582203469904108067026886715120865227785009540108284918755876479456360651666100,281811183622982011441178789212788634293,2009112175197613455678192703239323853173438,4660951427333366291459414853074321370781473347385165331000294057862196337143151191403277531408080355098473151,200727545039833596032168967220389950144,312791155447520761115533943363238531047359080100465426849662333593043547828707366367305380507632393237550471021966034,492563259969023705090147714185638172417758964653603892076695465865978442586281951539663018997340840460465926268105449,4660951427333366291456430306482889220824227928966038437763946820520150306746752854831854472212243970558898946,1508504272357963303311556163759670881964077197917982041198471178345898114701341690794448524087939867272418550663677416763864423445259,69453588535388801864630435503764289927843629255384779539167088575961445392321214043340304924153066309,492563259969023705090147710111566341195247996602490551856879787357231638053434766366213546115002194749900564669248326,32534797560062344927824392198828872,110282204948021791016895871776605799800801201482674969584612170,4035078225666242192098489240210293498172134752958453878383594546034731138062135238221124658607872842613760172016762205004,45547598716579421366169476522982266090102378133640842640439908513530968519107669929321512524513699533443244864392,171958756240023395438962824752521201486016083842689096349057296041026312614169788323976565803064114516023821561326785982957204365,20991059111330529894919174105843577331975668360285935704429522452735445832492057173672071247557146546732971625646836764750763,19262634879964700840946848026618828684423778217849424675298882161770924434255947000213315555641593423036118405153449104439502594243671014,4660951427333366291456430367220947543366521767220455616138613502444288551851178483513443287861075420421141482,6344158337791360161729851196439957327260728420491931190788610086995775946196383013090431395038258361453728864174280997390308493760496960358183973884,19473153580456413320390433240953855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2794462043461149459166876992815961239764574092857393244482639856867685446414164749853966846264771086193154777303212860235457956872267261025981500433994391575612540813324559710203695250067920625700841723597739738146075930031234324285262953975107250023193071045877438500431505305240089881850239913326539843661646838088962245492939863383992461919371508174232320459194540092166061352035877436421040212526850833154787791032179898419107277922083463218536150434515342265072969118300695505397692248555551160959546418096194242391602975872707558183320878040587235427778203997961292590586641721600630168306548970465731498561604159055775083105847618741098746490865171723751219966573824992611756944648443435528650195580398023339513521712427805511970719318137666219336180698540595114305279688601796822093215098706126834314618131241633716096224630184404497801400222393671857837255531118397319328714091411421762486923595087113858904057819662635372096807408817061300059275715701105705624015311792783293522665380744132720058707713530110196711000616743283344953700674228113829580002659097370588174409658064861657417924976777983484900687905554705590691489421656400704568404575659379769192431343195201161446479547276871404682223535350506667453743976779605619703573812019356844966604284436003543638198004318647070084748420575800731350260690165728449097177450310285748915730579472059233405019884579952993047260202599753299130315027950425564444204920983727189726900234483628040859684189253840781929330581394981324895615354872198209738481203579134096200741658529474986726081850507088160294257341395366080180621319918757663577943044242609549921761942958640989529955712317304707603292718747343618816370003465360893163643853023153784410464612460715746086891783368906061596895330734572394362724886149682571876463786797704597348801805892429703264775019174911615667669279291927894149180921453010480519625188884876241643142172056557137793916377027679626286016206894342965362958091037308257584492740215447852051901896275898903703256592657558694114168434776239616774113889332412932146879200780624824041769618453398660375476120621895681404318551208562151960219845583665997293462643458991425396690754739974378153950846206018098753940027611358277465796499880540119299367660830202573750212004891661872419607120154097467319568300903198211882817149869852376603852928632586705962072899763129189916655247063759013944373593270153077969633291199296898078059088666986239743524372565206601732287840473388093456008502000091190256067118599087960542221230553905394718272335060016469353267003566487423469645886038557357652027442897593590192766008219436496278723285025547475695729926706724593335348627887461788537233429044964466283467084093045081075264098721382100104600305841497110988028760597870556627320403184760389503037752447609901742911652667116149766869546822703190390268283270863782668773265449189244304192052309300353404253209856078384666101350923385513189366211789414080728017)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [171958756240019700898847585833347294655422448092880292698124902354049063710589165124688924393233260818454099081346423160163120186,523346077309956891974740710189803418034005338421831046980249749064517224313920369317653128132754229198329427662058837,2562385145426090075058454097422750733061751091047995976145655795604951185647699676500294003271021544313559455076620285275,4660951427333366291456430306482889220824416655175530656493959553039031542210668913868902837471276728921994668,33055360824657856037670830691995898748166837802634637231634333179631612330293522619371198405567666264806829739585644634682798,312791155447520761115533943363238531047359080100465426846247467643355940498120633332611680254871496755829064658433455,312791155447520761115533943363238531047359080100465426846247467643355940498120632003059165916297197125238848357512624,38182514092714936659611077070707828496992075207576346050567317827558098205336991373570206541089638354508503430577,38182514119593514170841586567914117438787146632419064950424084065726044802187418160800618821569661161318922696114,38182514119596248367746755077876463216259900294722763574881733228562375137135531090938350902763724929225331946931,38182514092714936659611077070707828496992075194089786882162252358085888495195884452346689177090011551846468007348,38182514092714936659611077070707828496992075194089786882162252358085888495195884290087412347876648160268457719221,4660951427333366291475331382156759684698026836734725860423390679600623955795409439149870162332815159569003958,4716002118272868932936725120262157662554787438633710139699439825466816383498158362619517398296982954417698231,41979636580850028591405077466718564934982929263337952524810152778459723866813703898865684159073015404435419551176275292960184,4660951427333366291459415095922754286419983685332120770021269440368269776697793340076879319524128886343447993,312791155447520761115533943363238531047359080100465426846247467643355940498120633332611759486661526492888682184422842,4660951430067629958462419757989865653688076296675734257899082249371190243788226857492939539580543915561956795,4660951427880379233679407833617363426570454931322564827005869812945419637378273858293563616357030738538902972,568963797615677485163869569712175728553619778162981719394988851875387435542720600380966861860443003139517,38182514092714936659611077070707828496992075194089786882162252358085888495195884452376423917287356940950440097214,38182514092714936659611077070707828496992075194089786882162252355162706798236942754496186776646564066749250123199,312791155447520761115533943363238531047359080100465426849662333593043547828707366367305390411152707520592670214960576,38182514092714936659611077070707828496992075194089790297028202041308401899606422819195078861831669749110504797633,312791155447520761115533943363238531047359080100465426849662333593043547828707366368035606678113254543787791208265154,36030112684215477910302082006893012892901390455623906661074586772300133953597799140936394460493094317375444718056129861629379,5406898473399912380353196300324669350408868862816176713539788152743980597294813942374327719713333435223028444901356451268,661253098997337569217717252757605726994991366707692366683389460942352219549250427660860444901242746447021901242021317,568963797615677485163869569712175728553619778162981719394988851875387435542720600380966861860443003139526,46276480200464180960736867578083061200727255183198951481673461143021630957952741144007003535435029137452721433894739266090439,79967838809710807109472491789789829997308063653159440996279615926112384991429515107663045249104983709648764909000,2562385145426090075058454064031650046339965583277945111668947735975965505424485223406892341215584118376254683111502230985,4660951427333366291456430306482889220824227928966038854617700444495654528760549680349687388219287625541989834,171958756240019700898847585833347294655422448092880292698124902357339269282625712854915476908284886839204024759660192153141884363,312791155447520761115533943363238531047359079989983534138673171317441425608113646197971016200668067504574834808042956,38182514092714936659611077070707828496992075207576346050567317827558098205336991211221798029047727583137756198349,4660951427333366291456430306482889220824227928966038854617700444495654528760549660545065349306310621963335118,38182514092714936659611077070707828496992075194089786882162252358085843893705487228841129276440102863545445758415,568963797615677485163869569712175728553619778162981719394988851875387435542720600380966861860443003139536,312791155447520761116735578682362369349833161498387556012815749977981425405230898337665647980555230846358121407952337,312791155447520761115533943363238531047359080100465426849662333593043547828707366367873268163447463757759202960979410,55317535860916653549544503445888948557972899619817715633556575232740248840158150190582920759328828836200629515731,38182514092714936659611077070707828496992075194089788690090157782318126357644330721411488063134438011485491934676,38182514092714936659611077070707828496992075194089788690090157782318126357644331045930041721561164794641512510933,312791155447520761115533943363238531047359080100465426848055395548784557553165404275694513409904658088217426121569750,38182514092714936659611077070707828496992075194089790297028202041308401899606423306052141139501496983462061651415,38182514092714936659611077070707828496992075194089790297028202041308401899606423549441052755806069348805095044568,312791155447520761115533943363238531047359080100465426846247467643355940498120627350112113845168035879450973877417433,4660951427333366291456430306482889220824227928966038658458271213661880658892130205119784029591475155896481242,38182514092714936659611077070707828496992075194089790297028202041308401899606423062574090585337431794278327236059,55317535860916653549544503445888948557972899619817715633556575232740248840158150190582920759328738744416604370396,312791155447520761115533943363238531047359079989983562113255031122398428361575821717345652445828499461106743159928285,38182514092714936659611077070707828496992075194093081708294209271764256227684074645710128040849647393773384218078,568963797348679105673755809412798015282425763837643654100407255632007234564943134658386793107572742272479,4660951427333366291456430306482889220824227928966038854617700444495654528760549660542646759563111443130856928,38182514092714936659611077070707828496992075194089786882162252353701071312867405625918512877160028607414167254497,4660951427333366291456430306482889220824227928966440638168622499772983486750739760582049300503047640082134498,2562385145426090075058454097422750733061751091047995976145657603532856613168494645243732473647189487498339730007357765091,379096925802206263917517155289506608838999626604431984367097186154225722312986601829093122833166495169019566404519603549591680484,38182514092714936659611077070707828496992075194089790297028202041308401899606423305972909349471759923844535662053,171958756240019700898847585833347294655422448092880292698124902357339269282625712854826246700913402165652398771036679248023762406,42723304368215241797342585235681860098956992602149951741611260179823429003442806947960702505072635643428818144335883694880231,38182514092714936659611077070707828496992075194089786882162252353701071312873388125564154370650642045122474259944,12357666999156435380728268093519223865049720405344108820759813046897335106038935052522488946732777519494427377303120704896818085040862697,4660951427333366291456430306482889220824227928966038437763946820520150306746752914255394947563604560524195306,12357666999156683337241746055924840681883894209789782728153663245923826635182109623740919634202382375105757778943580242019992666921612779,101234008057089518638925972222109481902487309560578939459664388480182969053867931605396388061465692373626620782697302707571478395608086197740,23261656381827403636820032935901637622068964078786738709077170370881472425063907423030431205088845452875238513479037179242550509535606253,38182514092714936659611077070707828496992075194089788690090157782318126357644330721470909185020046172896624752110,38182514092714936659611077070707828496992075207576346050689932437335823048754202054325806360596492974376660088303,1073202298179179419056062973713623027082983098850644412047792435470530736908784932427208047051296457250736780162052371006406103694903899571992048,20991059111330529894878855692547277179616998058212926354751574992381984203463285640193079164735893735948568010880269567505905,20988976668308006978356992768149201153416297456783166353050361725504102949703057296483779200841078029869466792390050938784564751867426290,171958756240019700898847585833347294655422448092880292698124902362277590833472856107947545601371109222963417913555970217348281843,4660951427333366291456430306482889220824227928966038437763946820520150306747077373385512898939027126579475956,312791155447520761115533943363238531047359079989983562113255031122402447803365147035640550930080660878872853006628341,1073202298179179419056062973713623027082983098850644412047792435470530736908784932427609781562361205265642619173620859503166433890031337608426998,646477346673689639513112612720051871818086464481267824182908850915760073884938973681580095055660903207829002747229687,38182514092714936659611077070707828496992075207576346050567317827558098205336991130102063134755328929547944048120,4660951427333366291456430306482889220824227928966038437763946821010799375533784332971584029737256416295630329,38182514092714936659611077070707828496992075194089790297028202041308401899606423305963005829157476881645342668282,4660951427333366291456430306482889220824227928966038658458271213661880658892130185303071256364519197061002747,38182514092714936659611077070707828496992075207576346050567317827558098205336990886713147890935229798985400169980,5405852754324312023911573587674559299796324769487469951471821570618877,1287211732179449110498473593644954095442969549792884223]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2639237554099760246848982005578481922890947496885923000855546049126530902038202738632390379924882893600070716134585864451521174783105466662308575479765713115632268305223186940572498656031940038447684733073124727371674195935428316581715985484690268469861157178791009436234921660475011468953333663149134225368425150859484164050438488021996638496744708141477227917409209539909608872986517696440654064746425510971808418069020609584164947675074485941654136674035549249568643221843636709155893288210178349637424016995669620823708249897601190310388474406149976642107222494255143860127617981772324435258545430761061897409602776443030153261421234655825684758234189959365768706487667446495853161375910831780256258357387357887342620556859962230419237769551204413419156828586532831874879462620679239097689777428704787463854808467245448703736716829236624789756544735204844893783938207861490228103219256390478498063544021583399074626985172111339643906072274785984229849653117709991320977924739053605511714991146342580907223905049465792592505723012911335247742350839292047967420484350836431928396246621425475991888410719293388225346368903025871724195864480712165278111424078037705607340890075109050548276445224908144481475556831670833956171747851044718187530928115097584023817836695735444550629953416713728060540926287977241073250847755422514050678741736671636436304899331961464223435279726916071273830249792968951618405280953433150153919600895025082790769472081147885198884911328672600330155493662721210709963661872050825377512340704237986390066290026059446248858061151027315807785510145903110731710361411571923357904772639400489920119143562942792851573748886545320318057675848478152405686704959433316006729080304077361243669707565855245405227254669906444357413323364791840308444237375123401914303331340327131518074574349585425117164156267607730421571048337896829622820877092892936177491892601528757711225215020193384829667933603703421535423470007899918622516540294002232859195448585970619397937057610007307110742924461202933995221475085797514062614539910790843416479858411392779337371243661986071990732971311394115572170000077616230143831136524783695617412087144303535686075397322713952788860772702814515557138198925917036435250487130071947540776458205821665339073071234115662156007946236943999284291647410296601745877236080823843708766956158259563353045971646641426768441703409320253796846484299670792489556378121764371878554403911324215721871041417250057772616853439318765726678775292578176594181900904715998681436372893002893436588012379731038063444654185160871027249944626308048312092149238656260916126789183375478086667520484812102628735900380191773978085481466061476704695437743628249698031944892179732194958284821150834820012877460531371539972059117615113774917740721672797740306387959813822405532051312719453042335860206306456810017387073609834415737465462656232960299850113098599584867281293194964179231198101456880714238411176833105861894228828897888200886580203525930522248209545455652938908331142299025019633744434114285755244566579157249781208724265640171642924909664397744418337627227893673777188819989190462253254921211889)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2971913455717807513556507187153643164091228406992456750380792898376210119275066907,312791155447520761115533943363238531047359079989983562115062959027827045416620592659698199999587507232087555881154080,24957425206977310700509861332334529504255338532992664023971624513367965000706967504747895719522247254707763798301934797043235,536890516939967494203961654668659986990213030275146533775338782512252862213983401809820922391109878081693498220852773,3560993287111223818216347829713141330868493249233987296905569670590745778598230170057563416451976963277575413807399941769,7358112523893698337137804773258732237375616306526427492153256340206063128877157540522569840221955427905156814,30493768945595642716732152037075595862131506063653386374819724332028201000749324244761937928697464295382616263098988354451153,7358112523893431314312388484656741743138469401655068769401564388499353593467504020980851200085339114009900862,7358112523893431314312388484656741743138469380262705981640970286075268672031591832306733338793980726001907594,4045165139252812760039789763426488529862611129058128658981718305854368838944020338498729562183314625184628428003197695940,710697301762802780700064258193532566137539982837955813558120876883983801324094260759441507553023958633551406345561676362865155818026943166624815783805564927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 57502294294076342418258907490842320482830147881610341373744001877774359582783020179385091770575453811833142100435560365996746169587031467622026025956354215385136041089134599988545558195410422444281632803525317211060878012445020863440167900104055377670257464291289427632215327611995048599839256077396687303447174499227103118623121212314945565480140515884224346249833421895859974625186621977351137654382107503095401513231152939860329715691428918734567457618400105625289153696890326798491558275876598635180636408247594520324850099155045515900728070193428271816239358246821374197646822023442900593864350799725561750193631072947695810710807283746978253019576091549481490831347718068065442630246377363235885781484504997609123533188760678968026181487721829270964305594218672790365104904947076792857019562671856523612656558208473376748769629844893348462693128655728363377824114508559185164631276214114041158845647199778863770912878640503332154785164630739369373958139455620339526694049645894438224303376471214001933514115208548119950525838420092083124940327528334561264694017510058298204792945621832669652706808195654241037082188814702551887888856795558730986221672827656855252181323196649123465948857413683218556361039947494245206655471625730759313481915233668696135053362852277567259738464462105965673540083940938218304691255827044011449247247079445337462249580963397095667997000219317318925388556071012453414579831126997889856523638207935853164685656062974302977575974079360774863937511502061305747028632486682670977285411214124622960720230243390360396102590889838610788617900275874584766136332816685245542518007003139624962273057345095198048344969215123693066354943337183689838323461423703827997110470842820707503851770283777967813274131799560761746397830894002251872565003014175619481355520344747885029252467863657125475843181023220037393477607601179920982337696836056640608398882568089000116028702388624298653910022080581381259031632742546692902035474069917455237834493401739055595441963834620457331448199608438943726109750954878492113113813040322915598008889437514523312022362663352629902234019660208827011572585426747276861503663034018204807083149578277533245929041484388376358660159137519180196854378411421552231789980917914086165353579406277353022886277181792800129780474777378754231971891794724712265722829214092856447492016563876744478887461820956460544048518490941355988642748463296722375352024194903797795515269881654604295051062685907387600568403797894030636158958353323098512940164961902010814877497756409093878038531880220007663937427938078802932770300402768109846824639198210279406927057877081811061613686385838508831860234305345048703839568150587473159679333164301884517180944111048459442164030139198989312615879312229869342018190776738325492170171958879891799854797799799986088095527869777741025892815286515568933250154780)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1219686991570862150468904776200124986570775,9048524186843715864454692254182913133136835136427309479963,4660951427333366291456430306482889220824227928966038854617700444495654528760549690253207702484315426225502237,5497680695676405260458288210000070013040770196758920655466121461927937530833673011219775441736088078072507075416572409886,38182514092714936659611077070707828496992075207576346050567317827558098205336990643314329126800865636224126269473,5729372114330119701447577322692996544857443416593091810699144085288997,28559851261621995014984613944145959,312791155447520761115533943363238531047359079990010525350931296404605179686601206462720269839116018671835328578435210,4660951427333366291456430306482889220824227928966038437763946820520150306746509446103523475915494812446472357,15991860620634469833474887132959246536817927208780699122167279421989550056871171782546843349597691025602840310306159452420731312510449866,1073195599497114229766768848021111993381785269815963547290504707063591786729255081505027050198271626037453767953281312948002760788773281126791393,1952131423417293680844102433222564274513907129978112693225747911149869482690472742772948948456560479655262432551169829940101732481254,568963797281905064876448895023681466547827405955325767469585350047779955776734997245034722493633086470544,2562385145426090075058454064031650046340061925915135315298649996233856027758957060202649567199210891097014259755585223057,2562385145426090075065289556323098777704317589890468142509199946065982657385532746720948866116554856413534221086874515858,312791155447520761116368354041854806153192425904392144635363102103523740154870213783826408915836065421754070892394899,2562385145426090075065289556323098777704317589890468169475728631445907276221167710470808941773630222416641021643879201173,20991059111330529894934852045398825186953769696382715575655968352768102262393071024036837556454149178338411954397193969973654,312791155447520761115533943363238531047370840565812416418292235868390628388544563012775307553479887180499269992954263,2562385145426090075058454064031650046340061925915135315298649996233856027758957060202649567199210891097014264154705475992,2562385145426090075058454164172345605893748021593538823719525003944762393160007407158073151974439771143149796474115701145,2562385145426090075065289556323098777704280534611777383452981331338926841643891992956185787247588173132042862230820207002,38182514110634535135368532246438035554992247482496404514511463495038153272636820691596923387878161997743976987035,38182514092714936659712933842999854266747122302767433672733712214319047678136074344845398237731871120174090402204,2562385145426090075065290357346756746603654420576267334486967225216884167119170517458577495789230427455172812264299411870,160040076175800778137400582064415538413852785843762638096124841415830821671920100188168863092045704866543488114850851776860300895885004487071,38182514092714936659708859771168631751255721672468504713880135012703741823831654757266746781684550446213115263392,4660951427333366291468366671285233368073140808809156847875766014251843556001945827000454075117085569157544353,2384667895700191240894594265228077330890809779962025192644275533131093017202879580850514507384020527548244053751761221218397409360290,38182514092714936659708859771047185294574585411402133448312857719826800589912703517481568626191779505805163870627,2562385146628653972102669221441706787083841329448692628698564425332289757805833285679941375782445995182601383676207020452,2562385145426090075065016149982500901213771027112078507248271499542017084799554969134283303257666727554685329738599348645,2562385145426090075058454064031650046340039693834001750589128670604734359680649232365593764210915315240884751429810633126,312791155447520761115533943363238531047370840565812416418292235868389166753059193477269520724324629629478167384275367,1408686131366197903241321828763597871991078105375703368329859852958737254344927195671772068401760572794911637055217149904439235164584,11539956786120633464941440394418430261799105820277112622937381490419234043683211297717574864123179372588973722249703835715634400694745513,312791155447520761116368451824555145472934728177656998086044826917057478744396872426387727063922103375777205550430634,131005322204237576875826275393202147629612459694331487706360437867640674731625289792264908658327920191641421953837048744019632431259554265515,312791155447520761116368354043347018762729557447686291458537034213516842451477379850398942140737792198704737737095597,2562385145426090075058454064031650046340061925915135315298649996233856027758957060202649567199210891097014259755316787631,312791155447520761115533951513372579300479490255261687198374135864983164841573438289499522538193800287453085433969072,38182514092714936659708859771168631751255721672468507526119804160115909719633723535217928940749239817714790414769,2562385145426090075065290357346756746603654420576267401893415911322768477955328111737883581902022427269138334476719471026,312791155447520761115533955587444531969451662792139585689301439969228660820871612303794107657480995161465809344248243,38182514092714936659712933842999854262223772785808727341798312906920442566818896984690811279394950383076389271988,312791155594318111828939016164312599876033622919985574092361417460651586339120234247574960523158933674716139830229431,1408686131118271655435983460399536087940153641027767695479105764066734908154679306494278919713278142575265055601867338039756459194812,4398207114772507293780989643410539490221137594532612916606368253614803819131203355957147570836787630625732255397487688126,312791155447520761115533943363238531047359079989983562115062959027827045416620592659211392452493114513000576961329601,2562385145426090075058454064031650046340061925915135315298649996233856027758957060201984953201318433160562367220292893123,2562385145426090075065289556319024705751611562438688298448525995612549535053547795270486303055708907965531524650110138820,312791155447520761115533951513372579263424211564448712731929664850784131325642041406268788203620983839168587163089351,4660951427333366291456430427929350424757960588013175101908806035521364637187002113009679343510482678796368329,4660951427333366291469361317743227933886268279368336519286745035446205098603549338669588998020566596584585674,38182514092714936659611078065597238684140562775285687777432616863013001717356817261340301774244178950734462695883,238297292897628708928359434013050836479491960597267890056440590816677551241200625472186096259971423857674815683882760559971645906,4660951429520817277266666533989018011531847889601180216748391232932013315397059317950817795027245551616899540,2562385145426090075065016149978426829261064999660850789413721755191726999402014587033525083763381922801136523101606099413,312791155447520761116735578670426004562314021720779304677158463394855265388460149891664499160777659677588367251454422,244591987909763624186083913837978237399,38182514092714936659611077070707828496992075207576346050567317827558098205336991211221798029047637491353731054040,1952131423417293680844102433222564274513907129978112685813244948567299910028411885647508242989117133801141075821780738261504669891040,38182514092714936659611077070707828496993510811256398488561063948778152879461006227145423284598868384857572096483,221998439138380979389168017767892728292,63885019202875597164885343583280656011699020220091623539695882772489264872867443766988971475424782629650496076263,38182514092714936659643674619804481735290645511076465660397337094562766751530187500684515084449909204589245217256,2562385146628653972102668420418049813073877621584445125921596800129053417750041865436515219616833078056707830816799046121,5729372114330119701447577322692996544857443416593091810699144085289451,20988876850167428322495460180005935452256813759935473567253602380849568362054453009328912631532216985929757926535754644357896333995129324,523346077309974811573216369862278808884265756083902146187026101571923759285296192593603308324568535185017648349035007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1321456900595031466005589490986169608944023054287320224141839621210286728989720287648755461719382575645618692043204274568273794663160142950833575141066891546236095442133712902406248919037259661991429636587646368550992163823340741344207401280292666441923932333460002564602381001716929059433005130218865310346113826863687819442441394370270035541408123571153507128105643031878905464987445960746272973884822169492238819711542261318798305468508548122845374847574745280522802176753369062536242012600288749953509432839073258798265223795863939520779390991186280028889429338291563435546784728694450327011632932803152375385594356030431715740527600042454253958359655963209960511839688000518664322331405519722099686655015401525875196164601472979916598370315955806585546917524990548759423263329932930133255593881781182997606225553760608034249182543201682496409758800508331638692152083856707592070254711312847286869244896588410056066988673215827816061252081760750995048714571908919764765042309541408761888186270531721080416782696122341324705416319202710221953762484445401350531034504641100161902199416369705824928330889172854505192009799352266760153134589736538256807130321822887861480652922616316868312400402918392667804274700004831761203437623247127651774733426853279213460297700613614035298502547750811450586381837489036073202903339748893637483587773531412652813625396536927378956108940721400199228166108377581476491064450281509023867801265804812939623640685372069175816331077372308322182600129877161630446688530234913696740411137566789797881033099188026355827458865342896125091754905571306656812284075672728610672650216147432634686381664593316194582280178735929059926812628629971070836047167397844886760591981239662695675102999676767410730890657153486583110822898921669385541332516411413952554126010780746352068334959134375033207131521346729727476499411229743393859730317229519390914774514673492718808222122636704868367484755641894249299643645500240821334517634526713069989890929429425435624369937642297116032322546814846957424314880208414814250863604251533871028262693400667740534864049916439378538215384518422094339350224767046080150309263244763310778757470639341061712757575619452724563321846219997317102897954931554529339962471396119894176055656674316115720555918969636790117628696962759197000808258122023835138494962374064919462504140387073235917268245799574466517938343100657499078243867579689965708459152860939870404007632722399462899946986522960203336661273000082460587788871720737077791978540381604712286219201941865154857401508129181514064876241680603345993239307084067145276491139313961166970658396276863358737805235298580696885229153313112577859843437952321972769549314824830006499246508178249698078943627198528219987320953943967543383513737014694866475752072442755900596382141206952169851489628849949133478313653332135301670396687157302968257385105765916792050242696095607808629458898365826981210673096278527357562782434634092665781932614482277066231218083810037613734578948732099840365681018345311757265986519566519887321826751386182025273060299259438966461271421396580497481811383137951642489592260810411897233399568)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [951960969014134773848520798969327750245185154351408382312972814899817255266432969272004978935658912529140,38182514092714936659611078065597238679617213325749886785310631358650569565238070869142372212262406477257778510581,38182514092714936659611077070707865552272312119572280250297033615110413453308260941160851977464635128796653140726,4337894955059856407792592966469877116858273026499418722453314605470726731679212252123370654934297582242368403314029378295,38182514092714936659708859771168631751255169505772841224152039934851110098672353036327122218503794105494674717433,291121134793357533458217373533487184634,281811183563557262187635827373723892475,312791155594318111828939016164312599876033622919904686024033611776521485286171270942732509687456167328149876028586748,19536142111303805924975656990285099903761090549816180755695448903652296035624089220490749637926523554142984041260205209824550944552106750,5124467356060794505785932201166241116710673809101114866361767691174517031602395332486190552925095440432353266046507006720,312791155502578167189336306450489084657800522362063670987690613711793067257088745905829255271829831722004614261881601,204451227295558129258576784034484465698859733262275903684375655853297037888359637029498003364517638056326629217742437945463388935,4660951429520817277266666533989018012084014585264669944843469085563738474698780257575380975675480087254383369,4660951427333366291468366671285233368073140808809156847875766014251843556001945827000454075225191751960607499,568963797281905064875052579525313090213394521384167241587357812304372845221383017461435887297120841087849,568963797548927890291341129637331300235821274581647200071245743765176441770536838201706974596663322196847,312791155594318111828939016163815276639623836277870630118710765259037088555984233418794447280163719402845398521461628,38182514126314935781598971956567637643238715411010344141629787371528401664969205460982478636762197070804416576455,171948601834660001680056691629196416498830909138206201096032439016047108411892209750583097463082287946996056598883679203491987445605038406601,20991059115025369871278428885131853834009340260691331063893071075850552360025783633547795954139824732785850510765584596188120,2562385146628653972102669221441709771144706244849129655384152641341688260326667154910456681467652442014047013356607486952,171958756320726092756874168635301893316130230098181794447444979212593847053428877835282008065014961506203324283619280347195358207]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 56502905068801861827845136829644171038581871743205894011882030534577544861740186474789871274959424982545589221668049893274570338106994758452516734260744286220712738808398920507300696308042888932758289782201461081769757731862838958263503546130247624231909858175731500438335133675933920470653447711471018595887711321644150293419672246348824222562201330929134503414469193318124888148237300575995484412745618225516947889953015350087444118903748054601943613523290701717953717322141551565214362459340539625911496673158146667308929549155213998423722524711318261505331023445306774052667795313985867146395434044867328530870865269411644245761202294909277820296293895077952624139440987970825892613093072780546921277686520009138319208142929404496824173849882467741096909453700010116072367686827435729419685481268213341560726208469483889070497931853592435091070539775972081361095654155768431683783031958450076972550678358261133429096448553611456841657566976073553913998678655273470795481157896398260617815340493297164092772831049796357821012610000293802861896433500410776338266157560816599339372404283074862065538544481961987453377189170005972426309504091734790206851850709544497276448462264825378445130563420686162822061276519008114026995279782261649734606149826543926735257179850988945286215806191587818116160671343949985279113825769645192928746372086733810071817139646901680206742519692388512279349841482235015857591621243998991790294960897658330486883610366353350248695640768965053239749371232822023073705235461008574064417686717894109174116862783490023461027386619249862808449528302181555179204462728080011835011461370232536578483424955034188590839933748278909214136006452748827606348966024538992451233363233340579423391110509436190503550030937457158072303203929789324708979477602572158752330356344103647464049980486731799838754611238684406454496003004964274567543158913164919866695835562322959899785469579817622957665183283371302015639900020708374890050358937801684972236983126585884972340672323875403163866823878630701236370754902976155135273336226698284831957505151220632017441896347325696508696444486655860606285741809061872872748826015174777565118261487912651582456942989970906933101360180558742006905973065777842903470005663559184159282170493594678236997485884241771852243301465951051249551372371829095313748184238623388622498681948076046671347723005426040780547761694031329391342425233784772306005379020406017250535760749034725034809079392045403883963001836792166436938535554619453887635454638017017783136200226987114418659892838186893670696144054314407169980032018246992000623248666794796133347469644655727289581521858213704189721307504975377120972343319742583327371496074627469361732991803460571140426050483655494414203373654591673316598928909059223303482801115480587649940716407436294638594221724028285485819774917905100295511850682053988141525133826023105279433948995985065162453579722278622713058421915818)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [171958756240023395438962824752521201486016083842666861552169108696213258119915619920433404950090841703578751558165885223339932677,148890899370232367044355818962690260145,568963797548927890291341129637331300235821274581647200071245743765176441770536846664925707762805493578932,34400779250851853524535127854824633,4660951427333366291468863994506818147244112888892666911840614368520561836769884885826515048754266404183719098,65538393181148375757319537923420349278971500734523080728673815616447940026548128111187415570287659796584978300091,536890516940003331760374712330387635668006464012187856963108276267215770112312217558652146374229309463050849831992508,10000222929513993695688055977370942917717805443812354975510876679858110419957885515342364855157156802440838334,38182514110634535135368532246559482011672831576872048804022609328188927688944142261957425187787077337023533661375,36030112684215628217027379532353101084471544566796802619880035171637478293508032084546008225236696237093668071034518499343552,4398207114772507318419822345701405806018138581563354276241902514295220854086644882835206120837203186829444900737683406017,3307929332865723851657823108290,2009111510096758504570101896823466138188995,3722383904491655605069842777963329573014099861285813766457485880374536254974282744721916251061702184494948274304075283652,24957425206977310700509861332334529504255338532992664023971637677404423570356401004577392988832709583358780204440071113391302,1408686131118241389763359423146781037817273659701795974479660826467191655723048254115914900405661544505489956329309550258256152214727,238297292897618857524914847805488803041248428952406334622283680560286802086239348483025994684638730426667777411013439189493595337,39593719909542588444287893309275343,4892646137836059539611004157136,38182514110636175773673146729684463378710297242134462349969442146489881142938432967466073034413075473688776785105,115890157281767527951108819662320767084762512917053614264748743674248240799969326702968021,37848016598387609428704194644624793233611366352199977204019301923016268212860784890800870665653556811861591483395681957297367,20991059111330529894948290513751751319144298329534053979763141480997136440995065617957959515025904088494712694881810187926745,115890157281767527951108819662320767084762512917113506619945079690478753901883016479161563,35534320707622039927461657899435758760872760257309607107843530123055640417679827987514072174748493358645854970242929946377436,38182514092714936659611078065597238684140562775308725644802272463492404117014545476189609359317040637483184930013,171958756240023395438962824754981858551396972257608161354564620065529292780091294465461287911177587943177077283505026312744058078,312791155447520761115533943363238531047370840565812418067613393650347563896719928563832257241510822738546687679249631,4660951427333366291456430427929350424757960588013175101908806035521364637187002113009679343618588861599431904,64639671967325455066451325512245048286514186446683373439982643198325101356621544934263342506705002683271681948897,291097155236843445023846813492963448885491781548395150983776935701618029627759501783666457757817204518313417871836824309566913762,2562385145426090075065289556319024705751641207024220130302323771741092831456363770314678964477793889928917929306366262501,291385511077503176863792358,312791155447520761115533955587444531932396383770110193026399580201188071306052040051220366001264688439925955436330216,18418250380649432011517205115321579,1408686131862020147963545257942036917017105708481707902859837016012404724195458322876735593039637099251164990701486067811601147346156,3550906373524946831538004395447504565734392835980748142558574907479258872728422233842403946131153142231416461420759465206,244591987909753947908883960213991242999,291097155236833593620402242969629783890104447483308376876559777073042262547739810698843291662246441932803748566008677919856114936,454392566466266553353252292231851754518322736973365938288468652530800562620446585218016992462311563084593070216428805,38182514092714936659611078065597238679617213204410379924877763041323701594960793487320652960922396127666741820680,951960969014102178288777599677092582491627179953981437114957761291204290718473616836730788220795801943305,25442172556068314858787156413081189048964132292073023002109440425330852410778458632873745621475569931020513173172113438604551720727067914,19310735824332876508031026382454027,2562385146628653972102668420413974746231798466787764075704708677474356946315148232531413592918791744018161892804282924301,9991681280132123353811588413341994522441170192,291121296498029971516866750780102524177,291121297052634362819298826292182236434,207379932694181875549610112120989170963,751371884492656922194650358681066602851423615590874389,195416880732117629594675019385845955862,4287251065323405396352428104894483049140856336177869948750049670362557514959975019468547515556897352834192645852927999255,137331726460517370487982537068873482315129477593055456757302078160793319334986248785243081026189094389244514507198824908688336114808086707488,2562385145426090075058454164172345605893748021593870053616049290351514926007358853327146869090304643796202661975869734178,7634573484879784161953686679509994890048757641424709203294810212742907550387111674260934703601975237516817884947465350999360398346742021181826648990326659857703,53062934981457874946140597444632517079931679911512819396134132834870463170080826901463969817153791057733592661372,65989313357045053032444298649361028078607436660704211964507062342183741644311631774288169104263557999221362769277,2562385147831107774482871033085238678043279815374536907568333445313178080792485742327009074523051839344933241100150357456,2562385147831107774482871033085238678043279815374536907568333445313178080792485742327009074661701123744895831888852270559,38182514128552493072790965930897573795016452069179582823635391603855274083111623568701073470854235097970543541742,89619807779365570202089984642827917768317734508643865531978733933640949904447286762555794706705183723297762001231100781749791058768173540316878337064447]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 565268310316759378495087015035761216526556112865424341297527031905971863993454744835076851198753301335568091867035927633421918144978120480919303821343846809448011637580289208216715944563419579857781103716950101238045931936453127153665920627660699480678972350392854009461783251035933268906447140562755627392773666376721805915582374551752453731493657662344379025628887239741659073290917763358491714091247730001612092340342422202154560659919478573144156361492530518688780256063884774675097817011122094126702003745480703760586284259434792333654455208062282887844431202405738449813583287971072521082857702259519697579958187362635595184051941876075830839939229649075672578759804220068226692764984674577241593039792528774322191412913001018236970329701808103121558067437889438967733220969850089920937821706772022595855061371624247986674552968920265151414010052519924694798588614496397387205557246758157917309225672748779508413867384626541725763194068009005535329123589818518341121122453687631862555981601778940476618635390861336688497882760356191951318583636148578872215574529318284477871762128024800642573717805330665631021628136040390339107530032854054501088675610184463844098183032266854208662031030523029238753771347539642479830612845160410122122674031846290656245911301032844895357567385724774916638182966423292944131065875829667669674529931794245064230847748547678412146659886582392869020630126499883996722989232650296116358432138808338253636532781525166342520182620675495110272873655015722884630814686901924211383294415635143944606440422031058639960109852439278461428205322155580442634232694024895804421792365233657781656702732460368276818490959163910961553134651229637003140482011731058164556621757683797107507810039612301791211500465423258690254469642857408657585327623935061084289553325489572758857970291622579288046715289249694752839941040335646712347231908008415847077999437223002789621211250521675107413084915507905967353712689317534643667694994796135926427027718735431272668485185733168174130310745490554700370217933116231551399919005199131031614294962057024404423246797282879607036499335726230077626681813617405352716743571460434563525583690935130840782027289309777061737886418397622242452199728026031755632958285111278168875268640747310728280752125195863959373563872324575651226336858833432147019594084513053200205731569799156405820266816386726363352728478625680813180800790309997050905015597263257918086133468690730876133209273555661263569472434352075217845983560155595630811391047448904192036662043930312261422690393276523027423504577993291256599849745049384682976916572438441600450711984889346597634418269249456257543963512671572207129591645838975707308119424175399105916415246563869861209321990308929419720789813014046330465053046844122698922579826212266710288794408496476976652348995537874899806498794714284703441988054121741490064050892937417169243757170053792376326069676600855383390649011249831471430427623680656901237445914612549670371295303627842636101331178385101684083648165093304217626947124069743254287756467108587457295172170402360228447443696995688008901880071253360217525068531599872319085408160)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [69453588535388801864630435503764289927843629255384782462393381592745466905215049857853580362777739083,4660951427333366291456430306482889220824227928966038437763946820520150306746509465916610652077064819518324557,26167181948850450904484394453069447386991960545145961550323720912440341920374947331924,18956853131666278552288926631082514735896215398,115656872318617111779566037853485318010,316485544778921713666688831770209295945841672467994798134783170620056569097732275997102784068722875698577775991570370,21156353386435786274235772728081758513187053843075255608049796015410911252537241981600171404161309707004507525038290914885603,1408686132440413852525475123113195348536511667043302459363051385423514801090717695599587301403375827300425864722522517054973467017210,429101825103293731251931702522550289767831519232839811740155307899150411481332345877440737557648573631342218758126190995845712855503835347794641318492356607]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 5027099463314657497908528301868631509909879270734141287213552836249673817737777510135586108174860766924263618476159392238409965939827005905765093117856126947044052125596737652381316552779124806328282247005499203648934554237403975990729207348503973231149470743531350892570147761123591416816447876540835438914244315218908755776565762364390422901966684518968709185483369687060534336988065338611538554534389175510457846299684436962664786946521671573666581426788707943558963137957171949288019715607721099319758457389241051529074069717522439306876349157879874017131495347348413774817351690635259813254322621586773714733048046003671140352326933385971309429680300429309561805882984066817754681400799445873034927939380622020803788736508389350963128395853026120456141051130065772541592585038666213185501350118925446460008547061986517837088680624291773360760593849024198306798568837952752958875747744438548073456512075862925105847481015282236934277445874975017542537081985348138075480958849213796941528934915632581145303097089747399770641548138322112201580612192648417742639469739830819765253886974296748880686682226806303350514895089640037269925363133595246907374103737051193905253976668814519458139033743365823632666672216569734816535211997517630245369313772452096954943716948003301909624297377295122827086802764474811169959768804407770986449244229955548358566226103642821373553528972357636189432609955911257895007714809879115964527608950830964770792400639778112884146301690905382093507253120778247598077933920908132625961925148401093679960040756546455947491835572225370818845128037515786205158798789262102364805572027113190444829849231316534563282861621718998284823867905257780073051917413206999499220345307951377847279380675870869250230217136845342212799483639244315385909104664743649934825393312025319692707308154462959734023452020822741377406777168032502809807275954974847727847478905982506079884930815561317968636711914187553237821237539159083622743031658978295789383296132908134592708397569688463713222986928470715973984390868251031235070840944909494757870578133511855319041673115375605528232150362625694183331589006531694191941114545070128927856554743019883290787368908369348361779273915834456018896804137483618507787487000200676644793985482833803587393537540738307312313746132293893049936772010495906746662039466124298664346625206140950375994587702754979863225281453708684845448677348097288458171753867801161808990631127464102025300826047449698591255433599977884149398816059798134016237328943016427513360387638745461678107670028631360928926329279094383538166981696506807654160423119073638256108186427653603679417950479409983819883461803716458838578549756831774412976235428819591037260340350910623251094004705443741993314375884671850042888375350455174522609256596830137)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [8478221256761328352616019958955601797832474274338962346089732492182793624571532490268305422139736]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 345 s24 16384 (Replay.Compact.unpack 345 16384 1359732343745914035379547181931123043656039907140545740484123750704278392137769404625538994030439977605738012740468545144160831412744925877132598207981297362804086065834943529127241738356667599540524442261064296102049290552610382253952015696139826587443675325646900712889438063259058785227171731741704185229589907476100706076651562780870035128520749013799403442733039278910607955412771230670061061483597402122816370436066368003612990182128268018279828598699334141229964230168018332637913060453933689460883532773828228728885348068165825905868589720259932537417017264123388240887163604138198904888326241014330226627129297281421688855242258792670959566113509501449684702382226854754433787943002870970392817129551568429461411985774239409758582832766665183483947588615731367654444108956696242563786601439658548211716523525998073706112219765431077843849073591592943385766392574156651593732610813572379048292703239679491881161603274653406560217507593858952340571987718241378548968309285339777099932199714460751859408973377971563707366462553703901257966632560207799097422418055795099732931801293371487374364374162864876645612168931238000256882449503071800744800525941477966681106560817066472043848852403812646566093250410754047663125302604843456965233125336965072569157740442974984751399226317284664870697211239316575627336397102979702888772053408671828667172474282064257705085786894675652864450521549466966873940576068311851426924320305962785040207836601892904702802779611720461150244183154696254167942725537874391036763329345383576478943149684703834931707787654997093499190984103833399451708620326937545323690908090718891968874196317941064242820496071397436745249426490180834040410371187218936906197057205479875403418152634655430209312847387902034192394166224397536915951949179232062456364565308316747221401199020819997047294172321954862262299521359651714619274571489584450636972883433)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566539144127393548374945240502602770616903332364918234765759596496154787848 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16728
  rw [show get s25 16728 = 32566539144127393548374945240502602770616903332364918234765759596496154787848 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566539144127393548374945240502602770616903332364918234765759596496154787848)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566539144127393548374945240502602770616903332364918234765759596496154787848 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566539144127393548374945240502602770616903332364918234765759596496154787848 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=104 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=233 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b48,b49,b52,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = false := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = true := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b48 b49 b52 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127
