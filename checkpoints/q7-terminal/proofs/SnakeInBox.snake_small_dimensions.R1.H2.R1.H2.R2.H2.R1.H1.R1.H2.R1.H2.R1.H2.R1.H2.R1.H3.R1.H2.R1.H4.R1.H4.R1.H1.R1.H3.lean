import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 8246941245443) (leaf 21441483431939))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 44531361898509) (leaf 79716807745545))) (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 683387635040034771392100712452)) (.fork (leaf 4276501) (leaf 4342037))) (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 84118612418581) (leaf 84118612484121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4309287) (leaf 95111044505643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 61027123585067)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 65425170161715) (leaf 100609542250547)) (.fork (leaf 100613300346919) (leaf 66528439902263))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 4227393) (leaf 4260161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 56630687899719))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4342091)) (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843385361) (leaf 51133264076821))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305946709) (.fork (leaf 66528440164439) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 68725718556701) (leaf 69825364451415))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 4366867) (leaf 124802288082979)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (leaf 62129722662957))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (leaf 62129856946281))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627952005219) (leaf 65428660183091))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727597867109))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (.fork (leaf 137997233135739) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 69827243729007)) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113811198713999))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 4522389)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 118209782210711) (leaf 101717107744919)) (.fork (leaf 135804115935383) (leaf 84122774184073))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101715094462489) (.fork (leaf 119307280506905) (leaf 88520954912905))) (.fork (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 108, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907))) (.fork (.fork (leaf 102815008776219) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4489629))) (.fork (.fork (leaf 4522397) (leaf 1025081454921766890906921844766)) (.fork (leaf 4489631) (leaf 123705863954585))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127005875364007)) (.fork (leaf 101717107876007) (leaf 105015642808487))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 102816082665643))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 4571565))) (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 97318524526737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (leaf 100617327796375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 101717107875993)) (.fork (leaf 106115288703129) (leaf 101716973658265))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 103915996946589) (leaf 139100905971885))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393151111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4587975) (leaf 128107132035269))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)) (.fork (leaf 4522451) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890977997) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053652125))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 4407775) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 4489697) (leaf 4522465))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4555235) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 125909316706469) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526599))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 129207851638955))) (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 131407143362735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 139104664576181))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 4473333) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4588023)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4432411) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)) (.fork (leaf 4588033) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 16 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 13825564750))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 13690830883)) (.fork (leaf 13825064995) (leaf 13825761358))))) :=
  ⟨⟨⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 112162266251316))))) :=
  ⟨⟨⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695307) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 20335165456) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22079995920) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30938365968) (leaf 31609454608))) (.fork (.fork (leaf 32280543248) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3350675))))) :=
  ⟨⟨⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2482211)))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3088419))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530787) (leaf 3530915)))) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 20201242676) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 27717435444) (leaf 28522741812))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 21 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 13 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925394996) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))))) :=
  ⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 21543616588) (leaf 24764842060))) (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 20335673422))))) :=
  ⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 30938873934) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30938923092) (leaf 21543698518))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 27449278550) (leaf 30938939478)) (.fork (leaf 18322751608) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (leaf 24765202552))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28523298936))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30939218040)) (.fork (leaf 31610306680) (leaf 32281395320))) (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 22080880764) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30939250812) (leaf 32281428092))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 42 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 8246941245443) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 44531361898509) (leaf 79716807745545))) (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 683387635040034771392100712452)) (.fork (leaf 4276501) (leaf 4342037))) (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 84118612418581) (leaf 84118612484121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4309287) (leaf 95111044505643)))))) (.fork (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 61027123585067)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 65425170161715) (leaf 100609542250547)) (.fork (leaf 100613300346919) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 56630687899719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4342091)) (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843385361) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 66528305946709) (.fork (leaf 66528440164439) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 68725718556701) (leaf 69825364451415))))) (.fork (.fork (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 4366867) (leaf 124802288082979)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (leaf 62129856946281))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627952005219) (leaf 65428660183091))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (.fork (leaf 137997233135739) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 69827243729007)) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 4522389)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 118209782210711) (leaf 101717107744919)) (.fork (leaf 135804115935383) (leaf 84122774184073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715094462489) (.fork (leaf 119307280506905) (leaf 88520954912905))) (.fork (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907))) (.fork (.fork (leaf 102815008776219) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4489629))) (.fork (.fork (leaf 4522397) (leaf 1025081454921766890906921844766)) (.fork (leaf 4489631) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127005875364007)) (.fork (leaf 101717107876007) (leaf 105015642808487))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 102816082665643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 4571565))) (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 101717107875993)) (.fork (leaf 106115288703129) (leaf 101716973658265))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 103915996946589) (leaf 139100905971885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4587975) (leaf 128107132035269))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)) (.fork (leaf 4522451) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890977997) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 4407775) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4555235) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 125909316706469) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 129207851638955))) (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 139104664576181))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 4473333) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4588023)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4432411) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)) (.fork (leaf 4588033) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 13690830883)) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695307) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 20335165456) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22079995920) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30938365968) (leaf 31609454608))) (.fork (.fork (leaf 32280543248) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3350675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2482211)))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530787) (leaf 3530915)))) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270)))))) (.fork (.fork (.fork (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 20201242676) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 27717435444) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 28925394996) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 21543616588) (leaf 24764842060))) (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 30938873934) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30938923092) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 27449278550) (leaf 30938939478)) (.fork (leaf 18322751608) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (leaf 24765202552))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28523298936))))) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30939218040)) (.fork (leaf 31610306680) (leaf 32281395320))) (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 22080880764) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30939250812) (leaf 32281428092)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [62721974620447916003336,29856974738307892275596510602104842,244597423605448176702958263867608043541,244597423605448176703030374238472605718,1644360053834124907879560590187592116539417,29856974740727514964439207943507994,180786690887057399296261342489443831841,24502874215652749248897149037776930,2341300876828104719811335405163223560130595,180786690887057399296261375476134842405,4496476306026850073976747790375,29856974738307891843248747082846251,13470597561010530488816491844017154292746227757,204715716399240931661029344854877540409,43567269502090665129625028923592763,4753999269073820604872522731583,142012026944,140940972098,145237708867,3644650234838908657026756776006,281815159004971260743622292214492958792,3644650234838908665822849798217,42269670743487100654289191162679371,146314006606,139865002063,140938743889,281811264772426257750606996552715341907,1287211731688800043706501192404475069912759643485245525,249914984625687904231177344765005566039,30507200271690417960916900147597401,39674790119581311752153971198857471,25962752021863400093065534578921759,25962752094399687139706233443356960,34401264525765547754731697400451363,43162096766047774152942870219264293,751328401830199965595201289394025873053751355124289830,43242750948432238402841872903016744,271180037251692689122488069898568995116,30507200271690417996945696361287986,265862476172014914599720371986606068019,22068687928586473165158954358280500,265862395022569459364472591800288678198,265862475835286759219624245176182509880,38944454997077333360948870497734971,2003742094175831478059071972453712238383423,25962752089563983969351706162401602,271180767438245461506337321580575330628,289791500535351403257753963260164870470,67812850122700180708908652660767746275963028618310320712981311986767318160424547551428878622333866312,271179956122054274810828167504234025290,8277866538811121434066732274238313831542586760643069409622454427666944362855216778242565225058636,289791500822561956476607493682885169485,34887794776707811614253449079099729,25962752089563983807211123655053651,42594189297145527381072347183255894,1436882652777240755006518861403308739207581226020245849,212692057483963869696599885472127684954,23447356888771741744569669006987613,41945152189828673927506035142103390,10544766670265815057580245487241964792448763014180277588320,2733473160643470340087429075297,2693952182760441666778899550564,3268289863133308068728265838949,34400779250852148744550678072136039,200727545010068633427437175704557556073,33330751237850246405865920218846110969744952904765419353879682177097155980850009215339,30830530399284353119650679734309229,305741587804222453912633502745214980463,2911758290802529200292499755377,4476666848432088471460024291698,2674044785497858175912212894067,148460835188,22392612138036380899976930207601013,8277878764509334950866012388173665031615247344146438780671014607487676766373265942113424617247097,265862475865002157194043504385235358075,249914984625692740376979467476850610556,38944454997077333451023074685096317,180786690877146625427060612515202601342,67812282637051843173655099830554775858908063309557560187970128879381289374251405044215750417122267522,281815158995077412869076046160164295043,32453915510862602248077773164024197,25962752096817538833002882751959432,42837340469862738669863241236418957,33270042834970842683453230460692093313220626032143265674045392038149934980130242040209,33512876446499058817318163199045033176550926887024783114201868589367298015780893102482,45110396607160740651623352146137491,138791063956,138790015381,138790801814,138791850391,138792112536,138793685401,41944676733798531495709248820711834,41944914447302065171209562179834267,139867361692,139867099550,42269195287456958222492404841288095,145237971361,145238626722,145238757795,145239282084,32845084014793814138136054742140231243084351195002384473566729074662429909548707090853,146312368552,146312434089,140937695658,140939399595,42593713841115384949275560861864364,142013141421,142014452142,143086883247,143085048240,143084982705,143085179314,143085572531,143086752180,143086948789,144159773110,144158790071,144160362936,147384471993,147385389498,147384996283,147385913788,147387486653,147387093440,148457951681,148458738114,33573584849378462539730852957199050833075253759646936794036158728314519016500660277700,149531955653,149531693510,150605435336,34059252072434894807460718433904930559735855469409971674349111830749245087801962402250,42269611266746657269405941041074635,119639282215865296166928737912486236620,42270799756893072633023721590886861,44217594224227918884573400583508430,44542112777886345611356556604084687,44866631331544772338139712624660944,45191149885203199064922868645237201,43893095480028267547037878207058386,44542132587345121000604190248210899,44461220852975272587126889360789972,44785739406633699313910045381366229,44217831937731452542039522345357782,146230333691189799949440516922312364503,44461240662433752828473741698601432,45110416416619516040888584421904857,45516064608692549449367529447625178,25963197756440607443559670334099931,24528032819954399256221503471464735199963857982414152478716264429585714477262148211164,37159692081219635016118158491750877,231767685644468577634743622648887983922196607723965308582804570603843535635661173202096606,29857420400348812471339365300605407,29856974738309073029331420629733856,3169281252668908119266956415457,3169281252668872081673844429282,2852329912262680086762054226403,4952064843050818288247934423524,3763492480381300689683561189861,3644650234838872628229737812454,2674044787859293618926168248807,216680227991626147812073671582868935144,4753961791930654664802058637801,4753999269073784576075503768042,29856974740725743914825768683082219,3941850147122770305940413682156,3248480404358026903089242706413,3248480404358026903088705835502,4971874301531059630702225723887,5031297842006212819711761977840,215350837716757361802056450171237143025,4753999269073820613670763237874,4575714142308998702819847901683,4575714142308980677426222141940,4753999269073820613668615754229,4833217762395335503453115126262,4734189810298395324043813130743,3684259480983130226464554357240,3169281252668908119269104423417,3644650234838908665829293298170,3644650234838908665829292249595,3307908780684086572791647113724,3307908780684086572792722690557,3248480404358026903089244672510,3248461060364195340917863092735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 172119314329575966873013386755080413598516751628407951125384650558865320820167235021283990852961069000300043221274138162805793378231574226888567215045185444977434633036797531916492918349355777913542274570585052362138720448601159115890803816388089524208002089484380602186873583762302883513889603952006379507129881306035292765199215424640926360037864335117879953621511428936686467948733719300119492018473336101914214276283498839706159884985762727086513733011072085705988751441236709423840778524543327181288518818718832744369054026505029153235492104339913661064869010419390696630798482090222707605943569740035163199090779201694021957389106425717280224692906275808626299841087029488565350558723359810266997133243667545510049758180538325226915951267703754929848701361465935433049153664156418553895647519130148669064220412574917961263470864002024781784047302154484084552080239896585852547810387090017513966713304218893859054317422862414409760904073814180558021955324591255854924781144992842282465948900560279041221883605819946219569171339465244583298297728291733558396612951054050702349987442735212985622450727631248792790506303313958204578860229119897600057958681500473292871957345413780131352609006518426245374373007909383947031914662889911855518723477712454774222043367940247177292725615253085586694797971182930227370829326295545981581950388216232690088307048061878249298352652404021463994820039315319597906297885560593885230455627910235525512536421248967735509900573953973532487754838601627001132293430883623363012134200829775441131101060464512137306771912686954697318915878847521097611634309717787423491173355083797425071150696100961732008936643826982797839767922044046105307627178139983442433793972282064068120484550239252597608826434657797407620726134291798899507359352600952496889793529481355694667024813248018052261716102118825350187439368981416203564217800490956695596804608333988410529117622542451388324041652972845064028759096645607355581534897796348373045333609889091620585709421064219198248655618861350166161427130642668333172843617498839351743103923368066859838357849564508061856944391440974547091679977448632837410775654540100608848546687796848483189827855181577604973905805022373206603931441033145906453575556100577098274996999049539448561637560725235171615884198983692775222128817619580175746794946099221107103154242218292603670839199276844014879650488010314246298885634228908529635677253226540161780676293066429452086769879951820775143526690205323539543943409137641562414405274748472613633004715277849623647112468574982286144074424242155758103963852412762437818626919889130880151620707942580108428101096752107347056354747229111769703345390032385323652034023940461170848594094778066776650725355296253825025128272239341430098323306489181340791473737488542135855785015154332300379289365384388213982516250206282749281894476487440495716088154360741170128059379220236557541259780904167895007779253338754927037913542887405838214487948947431740551564257431380322198262126835506288827068429219337557718165509993170385532002080090134319375308363068589006959836330038908824396175039159319211622143599513850934166507320678701303249500222995985401845531847379237214496632669346625065679321092761650266660651686214140577195711106012107266074515727955711248272872244384537952054263988415424650203475917913605594077427810912637378026378534145971913647616139398937011499019420569987927038791681068485920378358322377893940742907504104995092856677944271572948836506254823623204673798768134304463270924693889152150564935467178181160310792716980159034049050045041700747232351887280238423065125507384922177237627778427471783498371323859646231939274768355179721484460763441278409177253445067455385395602573576478999314608403063288624319594)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3248480403177309174984658391552,3248480404357900795702069694977,30507200271690417942902501370663426,3644650234838872628229737812483,25962752094399687247816819930993156,29856974740725743914825768683082245,34401264525766285732600836907078150,244588337076039802588127547318951383559,8277878765504770721854091117553652888888354307404910303492955930179898066152695319007987754078729,175400714450346771851381695739424308123924785664524,249914984625695158228618696735200088592,26611551472501989533895802172477969,26611551472501989515868194491077138,22392701337419202919728546404504083,38944771949623418457329287430148629,252563705030931376126233574522846286361,147926982188049394328566988931228640740972998820753808517886614500386698978197121843041045124123726365,265862395022569459364706811967606886944,1481023850745307100354381416260042961981985,2308629782568823610469485178274284269998627,29856974740725743986936147869995557,30830530399283615249872336041447975,265863855375867962913309200399693517352,305740289611161949215212099532488086058,3479275619725248328983523385117586881175982636,353584951541336113086410922290035364401,26611719851690145441419647567270450,249914984625687902164655582358061945395,249914984625692740377231704237939528244,2232717268081055605567942795601501629474177557022541846057234964900648882802172518920233423413,25962752094399687247816819930993206,3961659608259324773984574411320,272548494638800735089784183876890737636377760196208465796588873352658133166506137219240506,1677031144686099795064038543006562897465916,25962752094399687139712835882324541,2341280274929994897358997897899396608463422,10544838505996790878585371873455051089480949450164382470719,34059252072434894807460718433904930559736167701624145656002617282143296558146912522818,305742967057593103798700479629672976966,37159860451945310204367207345001032,11280538137644487117459915507465246349910508161107757503049,33512876446499390357267241006480539676088322342114606606404979778941634978005067764299,32453905642403350847595833979310668,285800814810803691075644055784470811214,1644360053834124851057981014944960557257296,2308634438760962176933665933857890873119313,4575714142308980684023291908691,47489730822237565450709589855320293242477733425583309436134607643176473178,265862395022569459364706778965074809436,249914984625692740377231704246262075999,30830530399284353209722672281719392,41216391921714895220887385137386082,212690516020836418285482280756957942371,29856974723799896564157659196330597,3248480403915305045320213467751,348928272010818129802198241841128772201,249914984625692740376979465283196162667,4068695219464141406966054714214613155486444448376258314048828158008273954701316717,99062616686,446096283949101959950209649,353583896776798888393265819896591225459,26611551472501694385977413647635061,11683460271360928952060639893885560,32846217871741440239339904334036915322734348261701096545627288805896430633351036277372,33330751237850246405865920218846110969745265136979593335533187628491207451194959336062,8277903209936486780156717022781981332632148652020635934658703141308930139676463607939800149267071,32845084014793814138136054742140231243084663427216558455220234526056481379893657211521,265862476172049973448723401007897776770,4282233123276535247531950838859133605558686339,26449272401930184010181749831209604,236968727547448260767086522290024252662352056466834517009813836425,37484250253796350409202511431045770,289791500574969112473386983034631885454,446104400660633770826764943,289791500535351403996074101564446773905,134472424053356800607020791140520260550672199455381,33270042834970842750853097530401316503960035312698740945778434945227580741255555191447,29856974740725743914823576639247001,180791640716103037802978328794078909083,2308629782487614741473922008970908514128541,285803329829580036330057194135986016927,33330751237850246405865920218919691708525408208591663467940593903979424889530349785760,35537218114064400044272287634526882,29856974733472189105224391671157411,25962752096817538851017280993006245,212686865177196978851373818865549480614,200727545634048443732645679314963468968,3644650234838908665820970750634,244588337076034966884849086602691515052,25962752096817538850997489246409390,157129178440825475785569305188822543174088672088752,281811264772427466086040704641112740530,7780102828306761367142116071880470456152089622664966120762021250341996911776495049972951397716207858808525495,19914371984280752450276400072592597764486571597561891083544396689228626163215282311869,34400957516636542958292661924270782,354244615769565360657607717522465985216,8277866535827181993373217410649811222604033616429939442918286539437349439984628699720849841984194,29856974738307892383735682780533444,33103021951285464729818228757009098,291120891097433160043116065561255809739,29856974740725743986936139279143628,305742967166545125882749791263095395022,244591987919657472651088141645614846671,265862475865004573717246933364547752656,271175493397689143943090824959410082514,30507200271690417996945697166496468,3644650234838872628229469377238,22068856289649154070303106226590428,252563705030939839788697532302248219357,25962752089563983933305310782460638,29856974740725743986942751649829599,305741506674584039602324779197553578722,28291953814022043168303664874131833974877515591304358957861886060039331948965905306339,289786957275600183955413381805773591269,29856974740725743986867969826722534,350936555684355638941192705867319153384,29856974740725743986942745207378665,354245183993957794326849152608494523115,180789044280397931634582743388680098541,24502874167286566609022247913329391,29856974740725743986883362989511408,212690516020836410021178788556307436273,25962752079892577412450068075025138,180786690887050145888953636101090939636,37321971167507476194809173950993142,4157623543998400245051357230701285468717755796599470267231131582526351238264787704,2308629782568744379888528690664498496017147,244588337076025294150126596262206149372,353583896776796470836774495817057768190,265862476172014913714006429475520647936,354245183993957793293813470082250150658,455767690506018993347859206,2703702151933648721566110946055,395348818824574050538010174714211944662250508940863827086290833997652353618698,47597786211129742904971956035047684075675237648924338875597173275609010958,3149769199276800080084595377185665918762872068675181868307741433087082074012390160,25962752021862366931282220647486236,271180037271499730046202059476307809061,29857420400348812579478538015904550,289791500822568000662839593871653606186,1010481754497466134632454810001772282405317773067318778133083628433532337560826286839126299435,249914984625695158228834904707592131373,904040344814216246511890287541567807235314452946588462,29856974723800044570442618959860546,27389162833784704199260027506714462413764469513269266968097490991123272551,289792230989302851790598324310127547240,212690516020814649356425727430185980777,10544838505994917615988695301111162089145938901406823224170,1287211729547928504647561370817046115738516938911126380,281811021314183953288591506789509632877,34401264523347253393620483181908847,119857585710319015125355296985217002404918193132400,271180036964461581656322212317681587057,271180767418438420582623331999615292274,29856974738307892275596515165508467,272548190904081142931538089215206498653821360515029321897664312703316720320068407591703413,249914984625687902164655577962431288274,10691910169163352806344408622477431478374183553507003208660,1860308491210911859163560692377142846385541996045182509399105141816136020248794097,253903155390880393044860577661767357426,1287202962678970613771121146122993087461635794192045047,34888101777375073651259213396513784,265862394705648344612942549387177366524,2308629784191317336301969152551000122594303]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21116408772147383485051353310544837188849916357844011798887090818288792205580337657329372354466285642504623184130008677819252080079416114298105118454553076637323156192791575042050584731325815786974869439219569585766267275459159317989878711918538974050186899401936892921737066405466931267852741433707359908980632201641444439341933135295742974516256881289634207738790443822286026578701066759266315749637190291723871909482810400839859846345376644733544344605991074042297351659901374457070905896100987237553226574154321101707748351115843292560822488278938316359795597451336784733674447679792711719069147318038046274820187943162239540420276368159391495689916779085484355033160908425698309851306184111349499379867687337474562929187009281382625275535912761550805951087985513269356682624359878256487984926867508810585651001746776378981721157049595396999418932705637022199321652761418036600498516807974645076504938072772093507662266242248681689635497454528800815372498600708868077436076216194912923846455547376699764436463940878879245558102409748963639668529753996718954703616826903351474012873422923389052042600765262868026719422100194885733994205107546787841339274544189112077471982964452269121245163176622680210684177796262762326625830855270163562623276727955426355580450955930704891210077574654727588021186297645152366986724750482265054207368116780265861935863250736052496612020849085021493987620326440316325845225889368357263597270017728845543127464647575376341406077138799242015286894796804421259911424345592618571435885926720794985859350794661308454696750899308361459771908847921410139455913468939459846198654781964025029609017086262309378054896060694429882672298297450862880168911127788552594615452130015821052023277658413128082077613326014469956852946006914312749825280201405107535207656769287716196500342770678663508870450580694091801286013261158961874570591833906995869505278960307216483606898520422423034179489846182704092917937674120931558886151907021483779700791789232796451910755067168526585775264633858024279746081521741807446491725286518925952314487403477675431389541332762053345762729555139684727866471997653028205297821118515523433274433722661592878518067483537961321082590683432139427035092878395633017035413501951178432645644049309434538412041078751241490323231901311494130331048901226911365027912830516793552752559248875993248125558995088989716538922197269680358238790457767715174353984775661795591729396270519783788329650841031298185820888015317809876702733571909636390681361062595390657276494171396421824614552508700534855465516616444491092333057218542896787024689672403943524588275541694374073795212518523131176849864979752519399105292388537373089509824639870120705940168895687866429872348391930164498198098862793465573041775682802730354338089470443729167422782910708056786283175476991577273274140862651675221806000585337581625676233563279585819854264160185686376013896769997055284429349486011862338917269591453757863517130692801660770888295116004584871410636474486247978126065109153459178341886485976841525984029157029318901413559629931709309211501495473581577085604818138800359015475763792094501036075089084336104462118517275368095663037842166379383926645200990964661017623430587048924321787215856854375459355998511890815495853013993353324981772185211456699167262281112384280588345272936658397457351952236933447312213339409826777925820445776209989360923613026509841086228117552802736071668334606602147535230157678186929996112359705909939119565542840640214419376836401189674012700744087994238503510375865613062613988780807947570)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [265862475835275876673440246468148991013,33103002145452433817909320525550637,271180036974392908297564157524103140431,25962752096826393378224862378366058,212690516020836410021178788556307436651,134472424053356800607020791140520404668059835864173,16415090826825781324099213093728007138472399986,249914984625695158228618696741105702005,44785739436860976929011275919660151,29856974723800339772459163562972280,29856974740725743986883362989511801,4536115777825355249546074100862,54455112777958980424831,37159692092101738334143883918808193,1426203646406363384273394832514,21905774902143333542426947486848131,21905774882800077508576728058008708,32291636405231357677767748917236869,23853123972658047144816119916893318,36835133924360283479665662222242951,36672854840491326993900825301062792,25962752094406770851597516214277258,29856974740727514964371038222587019,212690516020836418285482258762967061644,36672854840491326993900826643240077,32453915507237153225034192329905294,5427397541800995218319548552337,5427395123654208079483262866578,5467009204911340248280034841747,5397655544949697129464526443668,5516497788721093635854842369173,5159874335076400882013458011287,5358043881839388128300522247320,5437269626206829298261298418841,5476883707463961467058070394010,5397684562711358952885683885211,1010486231681700046405849245945066080643572833498612763213116681209115997119989512013480203421,244588337016604173149998216574647309470,34400779244806634040597222914266272,25962752096825803082427698349773985,2693952182761000181303219721379,29856974740725743968868964479964324,29856974740725743986867969558221989,29856974723800044570455817663714470,265863855375866753692341680591165985959,17850382530662817376640688100873384,180786690887050145741343654714395563178,16415090826825781324099217668520537418441430187,265862476172011286936547585587996529836,18057492942877123331123900016019119538294415587171498560676169649691628765544973770245272344204461,1287211731689061386545984753071077159515751818330379438,1287211731688832716795413882423629771671471279035389103,87588128273402520507124119655136813270384987553759181552391344,48260353860421637028565692597826278519110544110252695984892775601093743794,46935218561837848781378219472269089632239931187595981766301570950124278963,55635704398676391728308,330041766593454182076880053,26773830569670458128924066040616118,45110396607160740651623356712457399,2430953611362396539340380868236401094297677196968004233141626540062892783187367096,8440637150586399628828611915433508122204103958194146221943099063565865094747456821731528111404638224178025657,37159692092102476203906832300872890,21905774932368840270103697900541116,244588337076025294150234739833237312701,249914984625687903788257317617523233984,271180036964489387983281088936362644673,5279133646005376947520297604296,8444846466784791239714692010744148681142297203200093520524036716039724541335019009307816149718220,63583038065827956744964787890786264568128191337684,249914984625692740377231704246530512085,244591987919674398055284646012853327083,244591987919674398055284643804702348524,306421453807666707002934354933936559379,269066928249190925419718406817705848621568827236300962770511394250209338103030488757441812,249914984625687902164601508378623776021,194765655120271648196706815903128388923806323938585,99063207194,194750936535881156862761511874672274102826211317067,249914984625695158228618694538324350324,249914984625692740377231636070634526072,1595404420911676969007388216165292910117578776242132345,2308595886605814757216916190020372488525178,8378084638256998917075272505759302782849462842377656222428120017054786302703191598188964826649981,1287211729547928509964635652851246855308149442338887038,289786876145961771415217476801295684997,1644360053834293267727412465343777556862349,417059835556570837782629601667165170435629263375436992088882220798714532074901,39593719909542588444285720059876758,1022715409943288604324229269141865736451337013168808538331922296757865375937346597967515686295,60127296019749258126999493684473060761940040891785631183432300883838863936733626240270975729707731082040308143512,8378084638257241676579863610010802644502091137536879246529406545855768934638300398248753256535449,1022715409943481313119540100800696140484511664355062335167606374357104115650242670639658374559,1022715409943570252299582725637174763960778181232785007759890648714089297773909248665077749152,8444846466784791239720119764927147877802777093122375766204658746570926442774368583558187077670305,1022715409943570219731953294286868921886315024761456795725365730733051724358889821996298343842,8378084638257727462374019421290319915126825218209866453246164187187008179186341160547622968694179,8444846466784791239687552135495797571960702629965904437992624221652945405200953564131518298264996,1030865047214940336875921891540013950262367435190290057697730727188205586209321863966012020133,1022715409943570246871828542637978103480888258950539327137860117512187858424334998294149797286,1022715409943570243253325753971846996494294977429042206723173096710920232191285498046864496039,1022715409943481291407419035445492208324515446385512886651636313004013743149157531648327751080,1030865047215029268818958939044230359765447389025018489460640959942655515866889441496860792233,1030351214671146543662168579428375115732196414427424987385808925885965073432483474982561234208552684950954,8440637150586399628828611915529856187148423187229814047198348892774499950512658584416429630014248838777869739,8378084638257606001122186664370654187520518594972430026893425093695729316827503041416835499627948,1022715409943288604324229269141864932786155454442836993481007706701324539332651098931596957101,1022715409943288604324229296105105019654663478910409105678760012567577792412180021590658454958,8440637150586399628828611551279438894824222389830706517788553897323217628236498349701602803969695362801276335,8440637150586399628828611915574320349415552606272465305441685049390155624624264561007581342273287480559605168,1022715410672130377861674816123226507843812141714754127258622308354208593058584657510334535089,8378084640247263123053594827033926435304433317528694752283441967938094271864590475405838711854514,4842284962983565655817789157334593383151953548668191345593488564896776405562328386656803779096218245539407802271433037235,7339757814910798107131920868028027870450584054871109771233423171577150098750413046580177688137905941821068724,1030351761584045837865469856599176591366871194181969345549564198842433740828091790191334207238596836529589,1137860329494364062130705327589647696873277034681970168292667590968259593459940416673515349380013549491638,7339757814910798107131920868028027869898417374014348721280342785609562303342988768955199985196753654267844023,1236407730951504531529440779963064992933784710775578742791041546265046584932563644515423009690395439863224,7339757814910798107131920868028027870450584054871109648624800070692410613754063566837403725596030652792706489,895966530140478284562002059085452620837209152101360927890666843946479772951620521402017177018009685333434,40888035181666015489718188527087096467724341009236899017861691216125886877407027426616928648210927749236378572219,8440641630896503503799400349539662569956909452879782212786331059784635647288770478743555212725740438658028988,8440637150586366254031175651391336395757334889556217353386303357203671597192147319316992446647225573261776317,8440637150586399628828611854821453305094389720996629458963383060199286230133298545297291825673489926115104190,8477333128442307522610252164074002501282139796837414068260678399243794562140146535553573533087130011885442495,81921771187893438585852734458725278693867936397873492744278105605594760845092929054498586880117059264052803999168,8807608129236054378372422193564996522034259394223528450116085542360219996525096475400963884030807109710452161,15386804333527748725855964956521696938421597001113251290423625355780441676264607493761431240807932,18324642142602175003422824981459134616677677405961515933230936706740632512518032354248736610457087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2299764669361943925135603925271694878832827483724147693918427131885775485482948566203385256224081591997689249705877941402746813284113157720335856555984480099771596833358579837211399050831880730652568538619210058217961562072538206015108045350521813618317995705205266888410606560107353155996898958101029258430889854985688465573772148710812502658709476831919660658476398168010148095859722808749906122091469832457701058056634857026986694046225057984959502855924191531066394642182531769419614428989171400787818727301331892158767091905617964738306391579579637493799795313428092140139188013104219946479034696199234226946798122391327035661165752811544321816981907667288879722770610380713574161136389145958588910687280083546443948684038057059939352571939753258655192310103789267458492140388115940460329151980732313936301896112378225506281422447845110052815699762024815757279664729864472411115281447496136749359407042988555669969433441640296744462343197423031926432906507135353133998119275093863031998909034133580479300166850868208453675329895009759960423304885554733563504383246030276043668414409590655048707152408715874131795830148164271992431211408454624133192969121193062663731696118101910502594214371435540106319337548154939442148304890665657980244892031409427712762487350322867128833875666524065232313884464863995012575300604764708933065186959714743184516558455989803170084258963564932390558555493513235729659121960772782205527670984548260634567331565995037698130526972416556133165523805721798985731250311686901605585035644778402927937029918394541958375199886298995684795318809128152387268086594365264356466774509262066833879412867022475520951515886162179071574832158802974558460045107755333880704601286380807548627613793225456953916777036936878986332817794606034924600006436024353518067558800097896174296552612819412938105953917371314767826968968339572427278130813331965345236203206788316376416751688819972602119080989511422929381842399456995524942237698860353188678411148248997563560185889258728309486187615291509372001290068389691861551374569467777775527003291026531561626393927560019546424525601044796888449333387929526222339071351585667375606472402839113526383154664618748013276397555036673379479123007128470221588775881297905365425826312633221160448329366796558142782747391653304542397216847950539555031024935948936707457453138137549773976312047204000916827030542547936633648361601523772201841965158795481079302998900116229752564639912503783102119086264970593142514719505570091500224559872689558382424351125575165101697660244339503939630481043349190171471941588915073961456558581502186580696390957409986433236367073959326631623820937619129837267869382226643696513382232205512542472823303207088968165227916613476920927310844691937568687780686056197683973013182747863857312405083344208759364246922274279038053950747995830617004094178030199264142182399950671739377151456679487582171235945244159179137070470488085693913901878950122036299114379806102444519317618003604205677307159968738467921206323921296171080984220470952778332476426856222759266594939184592581291310948402158734465585966454393505421457929386324292823658588222142195942185432844155066528630564083191209414635190046134262249676165765351308678905914232923610156040007007642238971573331342185771207007729691320669065895089679548764925125506478579522468161410733907832173998751708567841950546805125781922253137598064100340)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [350923493198474048044319940170211464834,1595471651057511637145781069908116348316134054427727502,29856974723800044570458016686970518,249914984625695158228618694533759932056,29856974733472189069180193972197029,26773998929515800940641452321511086,271180036964486970131641859677476361903,85080734054259977307366594858267875000,29856974723800044570458016686970553,6670228798411354295501745248249089763760267745608138331834,11062487351322253089309488979098320861083539132,562243742569322952664107965569005946793866850190961310219791913949697553280533359473355191201068551870141,4605900742135530297680042542499799179788509925699681026227927700469895225626547968093016629135870008097871550,4605900742135530297677058603081340459935577632210800101187324963565111139321905184231657672153794807844673215,4605900742135530297680042906750216472112710723098788555637722695921177547902708202807843455180423484074464960,4605900742135530297680041753216451155925385665508856535221326823333156797093708053379776179205715206177134273,566724053040341066108170548774694346049662599418343387702987973341020858103851549741550253322758283957954,4642603442506474058378893950833687146907998130238893522977839847501523215535186295905790201675056226362300099,4605900741862123957082166719745668103993175383595565317950900304244024823998264273503610486481278900260411076,4605900742135530297679545219263389393146354543451534205387827244319097877909107504116123469638857474722338501,4842027618179455077977163604039340379204501098015129109870502432274578283383459699514373016527787371436924641488268269254,83575145166166217111386574862217273309042163718680371498334455679278591330293348173042066886346584029696449124040,4605900739127893673042148540607229101432782032861458922789790988758041435933637800753878497570403855424919250,249914984625695158819220787058845587157,291120647708510662520489239448689252055,563978945224775558536921960419580640365357618184067901208618727329034689488876050626275924493822151145934902926612184,291120647708517916223070978194240378585,19960139378827648578792758921860828,38032207401015223070790072940232888013965851152164962756918952886633926114658717995694338469354361302400840603357,40288013329350044784350,281815158995071367797147947480680503009,4605900742135530297679544429980041369283230288196821578270999167214734142738009027160995811318174390834796258,3733735970368301969457898133220,1075147476646623715706940407753103626270581746245134898011864194317294511064002175919962880757482721449702,23853926181988661291393373482096364,36672854840491326993900829864466158,904032306555553959090758058844574930838964656335492847,68633269356600836348368442854080560629388400792617339537292964739019143972916292620300086311640995569,281815158925745516080961155106438649586,446104105512724192085251828,16714488301824730090027308998465270,83124224990270633261367273377342769222233747254874090216815125747538031314937830007319591753689358806484844615423,271180037251692689122488069902327092992,4753999269073784573876480513793,249914984625695158228618694538324252420,272548494638800733101515060665348891460088279288494481264353953887483828441264972769793801,29856974738307892275581116633093899,9024147946090807727622075473611911299459689902508081420044,1101580559825538052688241634953925345907136494561400589,3179183572912907672899575453463,3179279078495198955583523264282,350926495292236060458169623517155628828,4620115519281196239154077117571564452672584996218171160345339244331899328832363982847686288322659661004525753154748389152,1227448751982793314687514552857011179243008261528485530816408983198237583334417743464750407309616147404580,253903155390880393044806519076834711333,562243742636092917895974695336473737015056778388857984742837967990926555491501117719463364279978038499111,250569781907624042811965614090527250216,33103031854804450847416890883315499,1104521098978861947449668380842029057175752682901149489,348932491296809660466281005539713423155,1121686338243741713133666321381497766450997,211377432825675576805486631249079179631857734411931950316555918200767827736263429871900473,348932653486757012514218377358037030715,33103031852386599208192030580414271,281815158995067740428888890052562917184,960893490952161688511610498764155883662958508957800271,164843095365997562055793276340720113489,16415090826825781185439049246832620016466138963,10348547685045391043256783932232281777516058454,272041222134016236046522199,116927892587787994646619244718189395108429337925471,17201523623840541539299230637102944,44541984052677983956524303715145569,353584464723875827563219733036420634467,2814875559135797818339182035558522377541476,45110396656728470197317215730112361,34400759436557670040780546606634858,25962752094406770851584319121528683,2009142084206316353665429595411869469874028,1075146656427601930034822675830000893749084408709496459561996673052041724459168463857956646417313334630253,29856974723800044570442618154555246,2069001871613459173593639282677774916884335,16458891953818143886143477998843836195359790960,1227448751982793314189705634400970989216007404947336110742742215441005796471723304105647312891009634473841,30507200271690417744702327195735922,78196047268619291267554128665069949800579766261620,149841293819405599986961051380767727448598267638381508406779876746201195497861221060608163764554176373,45168371497059464451794921971526171116412447290720362808179964748831659895,875458242713184685763877126814994889669649835926269394653184857976,14604483842678171126063670352779131,562243742569322952166420382393862036253261194827701374478488019244695382096633710109256455936959582410621,2384853701186640497259070895786671510067070,14901702350301287417710787111320120153404264190971763690410721137606070012490249283125561423087826666740370191267207963396921302318159744,13470597561009150869015588264451101484585686913,249914984625687902164655582360477865859,167497575985475619003102206428257195908,271180037271498519054347108591663323013,271180767438244250514482370692709619590,211377432825675576805486644413919327917959959752786221578891410411745468907933829092349833,147926448191286932292015894825974115981683346486383496031832538740127373961913661875612259107971274635,4753995642296361760984998614924,2911754666534079754208972740493,275034807086108365125515593928799871164097759529332630566905285567827468395191590993532815,271177440786321753299694869087009904528,4605900742135530269161538084533645948167146032714075952464387438474956835859793277366645579419740909655398290,8807596929144443907170343563094705852279194859608569533568795736584582527216209894678784149927165167128876947,69180182255901008317810355042630710090433178035480077600054667267459211971715350014013001459629660053,4842027618179253238898318622002152812027377092971189048328581472768800621761249540744832985000617354768751139496233867159,15057351486400910024049241938711008498377244618055707540509035305378860849691699713951,289791501119667565757524818067067639713,34753566459991996993285567864544328569911840258720259228407742,454392416159574851450877285734902437952459132385315471388272260580856025241067825368492006115401578887983868439271413,117296568262402144723522631511233297974582092503033,58861732675204947797046460194647289755763950407158227212786687924808816639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22635055911215501623615435784972283866619970206605346887976050367033091627686908238778113138641900102828250443251113909803294576280069395292373905276701632355435767960548044293358553913794070513651104166152433765615345011958375409379320150182467743805172671131550818452175952365319031863567834885060025268560272207883530717366169346410015019899411090832798701461430954209820008572122943305336173493481835108058424019401986694847439582772691842378597038339436014998467306019467467891316133611344402529435096264744842495058587171347870657080587676067625980059942485888116912199141529852080473025838509421162514275227644284450972562287346821366675727115976897936389537653526768839260802391453340185379164052711191910615398899697811774905765209422345497280098922038733548453516625439435744786943647312199009274370440558272840698092996274939596446247179256725784355089704622547322303599363849475050140528935494567758184386659413065848892419427753180743050579214591769043718399429094909644668720372799033162303993575777459110354233883466166682438310220770751976317638680429070215225835466453376491915314763561159274229904162634067769193690401721300577855735069132078120442038167975778734595964347694071578961938694575622301838891495807015513343688469559112981591033821065683499535983575531528280717684197979321169680032357286386420462457189584163042885313560206083582885659492281527402854817439289857020163615672136884510236496431188720696989434948380145096480589824909621698548697584024382166913937904298134260686803227071693928513687896790459185271007571273603593316619101906700703883110862867694703057665842654874051680361566622226305616377697508265910298714487939911299495309633835159605786238349032487139419546832752121853525420766702632411993299996841389910378361961185509897125249700914072271591286002565556862199020757006214581139211589323871312041049120873480226537473469425107437502984958325964091426744126811737504090217699276200507246988743958381919666055490453313435794825247016984811054089124768691848162411181950379631607985414707031321190257479633486398802976872974512052373518162753793406753331799128542623022597630993997467398928096015016309718582616752588612632650829289558607086016107234106554940139190269608215623582215926319523208752024115319747044304167809672915207244332139867028690605635168305183576929187844730585937611081265168383635726292267468112994142210342374070999851912555877106819095370008632230396422099121102324416133454949891484925813803661156838086303206659482083597955547657818033759650199894636731751621852219648446925395790610727308341343005441414237573771583804453285662151858042472188847736337550915125125166619815422661181836307281043935533444541948574605969758164745860708611260163704292765867786796995040737378305116678325377217696640206146961022494460185454522514818357521897492178920045389222619338084338018537376012284382338036637237560488942144399454923422832170524996175772411885481033326361820194765235933181337160423767730944947855631130444676785609749750060893519375990326533791476262560829836725791522591638172090069497418057364582927647916401210224931050230042169575442661049516473216632480722752461537256386396736983134785170997966484461239633314607637372433665599814189912969280113109822984932876539527736125935076601720422022305813909534687300209686598802039758334770965608757194828330947254035617370920019561884)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [250567915559458273633900463311363872808,311559843029103267832365145351284041098763549533553852656535571847285895780228833576816108814438522737664133659990071,5165090824449295577525034536311616954013893320691779256443709175548245851603660137048088218483106901210520824918290536506,252563705030931376127170446398963357755,7339757814910798009350712619871370541933842277338379586302559951445516435678867681796535577505734289212839999,81921771187890430648687859311786628664217397789833030443012992770113540294079150484266177866516357230532493908032,674824894396290433853019185524746907582047381219287728526996255571494359729692033885678368143232132425058812110837830,447606166437992490392351740450328299844841674001001433064397707378,68633269356588402721082572250202969509361694054230551094487857106304881465992158358834473310978414707,679756758813594987858809969006249902772256889483082208146464756278532867079079343933639088032685473519987503305136247,562243742569322958134967108091069280670402745728931726153972448789124341925832700987131362133498996562040,204715715923878002532706965746575612027,27098388731364037204315770187913340,10055260176243042829856988679137978673908991340756719879002344416942204172451619575579244952970051057237956734,249914984625687902164637537175642806399,3248480404210452950499029424257,9220451074181039738352255998070936896741256961144644868227,2341300876746955265890076960502016124557451,244591987919674398055284643812219459740,244588337016604168575079567908094253327,25963197756447100751516811624716562,265863855385767855564563582384811284755,281811183622982011441178835392545429780,44461240692661325969784720385841429,244588337076025294740530550191942965527,8807596929144443935689842181799755737303100829509188914184939349187962612472458305288122972688205124058290457,244591987919674398055266631612733233435,289786876145964189709578563828674337052,26611719851690145459447255248673053,35040082112026800066101464463836641622954608924856526551102502582567512908606785411483574861917469402578940390248293254043941,289786876145964189709578539635391994151,271180767418438420582623332003373390120,69453621983529977125564980433181790103277301570904787529428228085889068683778031966042733843425892649,29856974723799011120428926998321451,112906711155229565046484294556570112137234322364728,2047303554053674929169544233339854224267578,65773283351307946340113184093143751315354697636171,30586765075305890992618952259606943,379281590112196474980226823061626650895510532691602075929239612314644134232684061717121604534080381934837636130216366,9244396272065670874603466085028884535196787978255118965177,27388192150634688892854760921112543995640785569936315463037820355708328413,36159244926871381816103362377743856882360564049085351380228580,5890259964082200073670464268552787532234054877199994531801123067734984566613143078751093569549214831948077549,3405341920109529752034945137167010608159772598139298327561328237208685125277925422735520660894513945448349583620803345138345661662459588244429554601585656994303]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5094769017829007539108827744877125670792054836292977484291673306459668422567868869049137088921705079405956102752799410438425728011401114193899430926561477200788459973452234236417014303530012138268904673050759218914724612799762681138568476252639907043216886734059243062635520815078227816129539544677178983313761971888941895383239413871967943913687329495053630115939782528826768574386721779385815011771942730577135968082412487932958410316218798992796606641252467526431141200145703347264862824670995670094899681051394962741425971580658995364731135806442232470926866033331155774547788983572213788988140012094667247501634858453589171614241649912440949735211241704782525648544005312909611149421409606566197578601243641896228613633123862099465777194330887872864451639914208643561691765489166608664824055212683345665562538333001108631140142505432709543460613898542896798994246037426262243127339685080627210124019335280605761755328994429502372205171799535359389033275783437139634862335764336789278127606233650342311696052746330321118682126790566061065392312163467344571770908416292583575339219663886281047417857510947263594641300444362368511547540928591340094566713460806777268221562285408063484657769679456879431904758227968621733874224650088090669007710379517747132789297850865784794163438732774403480450772813347119030180521283705050380571075376351461701873014002224411947473662739238056921841113810944677444083556971010801281740985490432754157304248707029391130729266241528891521089565280645860570852788862929566946187509815176301247160615415968700307782064671933996899820701019963123189629313414252510192987649367562902011755948237900537998107457796237681276354187387501949598043191823821743132195677556958097339380427351963414716854517978670580789446721410511327768038496728451779325420757954753977093333837078621492910501556493361442887050280654371314725655322800520014118940375601099535172925773567397854045711623303669664402228039957691456335814095887704369554337643413703854675456947258992442216059110068137125852509062114993192117829417319880019865128207455601333405995297343051034063907357222560513760896442470596908002898255029189290026971086274652685138100378011503234690258312000969241311087870696892274030998068032418047234145104975156193935209901734692464113671420099360950399598516887822211953186755170054088296621518950524555932837748034695534627117306093166267886101790457476031220039581789941464806573503442035283870807865986074734747418101310655479037999746768233662777691432528249957011316796635146182746122715981686571107108351098890803068450377988957649511958257986179326159703528301665833027490328432410399994208542296534397417583353506707440721389656008846423845309168763746803704857339159366956044285169497179374174134357778566571701592846776763073816626355211263063413743446084152061090296093041015599870089860275708925360988941664441290648190363740254302440978494175389795492440190272990081446911837488724)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4605900743229222430024346744152184664380986066005548131697938057189373461823731644104001628502160604846463696,362782293726578870575130814227699577961672683007830568141653697747304704121554,362782293726578870575130814227699890193886856989484073593047749217649654242004,1227448751982793310708746536368262186672135848059617485980764241146731708390663258593123290610719913482965,366887454814187672286943430155610659543,3248500954916242623680628398809,13470597561009150869015588264451108081655454427,295158435182845389702716197086975486210921645292720405382700880234756516371076387934453857272016722482391575165037502559147891420,35374374528327423139978554136730333,10294117754272594711000040103953495630296770800675915489994971100104707615414899149121131503642915530594589409,134472424053356800120242930430915577871299337034467,25962752021863400147113133523081957,10544838505995675841324780566001187306464323239841277156071,281811264772426257750606972362654227177,17752411424510602184192981357422851784478038771,20991059129802625225391517703395245571078353995434454735077522681007216916570356408409814617015079317007941600184888557935363,2552298234094413970082735337483616987667076553826646348112409602301063465788182125684669684767666873247169027859672046531,4605900739127726750153668642283319202097769688232352681855915205871158263134115935642694196765827181484448718,29856974740725743986936139547646927,562243742569172194593542258095397690714879069880986209145054566666260820886216465632718076535481198713813,178647784444361801196167209891579034591462107896013826290899227569825390813014391647728978233105736615689782558231934657040166862426096278497,602039698295283269100394928895125912537025861059613689195068122638247486880962058770241195107867286043459194917473903159641856337304985543050908445809370294212853876077895734979656115755577569108061201734655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 388178039006681609996634243766538729170161163100269565524657120505767249355430654401709456534491025807524615628582861893757002250132206182630480351585468247885128952614191447745917287411436684202058229933339570113021480450148494430439902270128502742469257812257288007714021067481041799344712673954467983327789357900484309287305791965576390994028014432192321574113446884427655092572042277647319804446447395093857180711883049735800303647740120160490547527132117289965797283772183831349753456086845351550168176278626105744697745215702932316724160742531171815024279818489986325331177529905597483734326383275753838840225019018351929099936670129073560592459132578701274602553022647670176921300628280026775776075761575062404543106517557923417533220172904325936239472793128031843850626876361994624151016940945946497019283333495896532779874267984040561443860083359981030123116673079578786537038752819031855517794132923225812882147571236610075596106091990417143881577666852386517136258966638242011778246276852574275877021518147674261251171643508655851035472131120977085112966258028708284031423938320651303126008308914723655317575320773436243204154826707645064390405239566625533384175192076215257680707538497908285129711133816967357322292740502794907709991646386428786884327016693062680017632241347853810079671710105550159224377045937223396836661616973441960893101315889732345801465612842637940803248504878901965473172930767001131782810689339272249553079688394832258045178058173975814718182525228312607039361400361775377134619803350848089546520951870645213380726140030673914184377047489581223635166467018519740203150223786571323252804154111420965104348869385581627411859347110656925594887240323004930171355728187726301637779814454760318867268396716904048374194546978863211828420701586716254427544313438748728137717582937679437546716046028224105627594967536739982079398505479128453368308764280880989170820050746410689989197168692549829041052878311117746512910610185706016019785354662968510975916921661554127096342409330745829548983291916407741105811902640906458904063650302637081214298857611402480122543379197122443903832517496138116783001386110521781650654468065323561163480841223659328376529995485812345000004502249686640740300057602377991604021303390715361239628513038904374991395106153440143551767877507227921986046751432426921893060721049618130589854830975479594097019740625459164700150115635351512908629311145459637588915099324015046557249549479296540163569524383215986757384491957290084461759213303225920202247754634842285357425001122474299495477691013837429033583609009813090498619247983508564635992571937814354331507475477712112776884219775510016673694317183672540595737182478869340504475200403883932736908130837796752790206214442832215775782972062027446622376407199177153832683834467508066344053587487203454065983431810458442105990417235312708)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [82372746414475313363023651272197162394977553350391678316593297562880248305034629959414041794455193744636437961940,4398207114772488927870274761655745197757983565645362525735210417502477105263418964057434697023088168842817794543894764757,32291161032627871301385623163083990,568963797782527026916339064617956917627787428229778692815308705254893449328220072951134218580990498020571,774433391207057983496656663324338430754326114196714904857209158146156505442558054549702482413305364693375587455754148383535210725531972676984031,24214223689229762262756825738508970000371440267258792486551651536502924956644934649825763198643549484085422989769550773470338188776152290,4660951431434394585651019702724712778365208534348415281052778554146238727828357497609196291280172389329116394,281811183622982011441178769421579328747,69453588596504854447737518840293247868839626908096710327074309334655258661722704090486981630412037356,69453588596498886326066989872371249416929126705075641522963886280528532937523434959159795579254578413,34400779243598298606864944455752942,271179793575574144163236001569347214575,568963797782518876784962107231484056916679433154370090391394599309155517610817991934901480876880489979120,44284947964670272287003273221154711858498705342282553329119161648185351409,44284947964670272287003273221154771751518353416914412565309587290091429106,2743953286623063117104721869118554530004342588932901098754922367099761475305259409978579570943996457995380641927557913843,60127351070441565095375213863789180548033928824298653795984084255562457524445091978675953750251129426464737434869,3169281252668854047483320343798,22478465324016133055321881551819198709795574488538325801000324031281246005700685086544525839420940087553472582910527794158839,22478465324016133055321881551819198709795574488538325801000324031281246005700685086544525839420940081507515247206480794983672,22478465324016133055321881551819198709795574488538325801000324031281246005700685086544525839420940087553472582914926914411769,2743953286623063117104721869118554530004342588932901098754922367099761474939884000645854003701879352007645402222901173498,2743953286623063117104721869118554530004342588932901098754922367099761475305259409978579733252800560186716157136615873787,492563259969057301261313751972160845603037264344560209417051191943884889504795491572323140403428743323364496691535101,492563259969057301261313654190952718892836616964079483447853486307874631864397296786096303623930775669795412865293566,60127351070441565095375214361112402132813099796378737306048049103916726242725859917734779811224658501116960546047,244588337076025294740548546993434565888,492563259969057301261313654190952718892836616964079483447853486307874631864397300109409761253806046735000528371162369,30493768945597897317613854661716547567714981269480235584826690673983416224440960154707623421908300623125455722508523629812994,16415090826825781324099217668520557210188029187,33103031852387927499872723498966276,171958756391323404843309113546862970020419593566254232751675554944666809548944411979717974601786976438992563731964676850877308165,562243742936466097309758066959673577657122317040422637102307106562211877886722366413469140999143394745606,204452714701770814861737227060070231114664973693515753720466092260211346474239713685204538389029702205976753719949660152003665159,591067824484772121974910179159918810971029396008238080444549305575721306676409177850339193765259012022534945381096712,38032207401013582499068010907139165173188909855170147828445933082724326246620087712183875367589957217882256547081,1287211731688925273599216377685689891085294655686057226,1311048304849870184153524692465858558389564436106921864067547789707893823582486027585493019262749567276852444685397749329919397675802409700531467,829308994003760516780987820885407009245569321844869865621872894690302131369293523856974582855050272779355075403764249006088452351435751045569804,4277353773440771492444026423808183791864576284772525213757629709786073352370485004726689573927406290633946641706852818189,3722383904491930824904034992885320748012082674497099070413414388913991238335211964691281961184345979833389960705718983951,454392566466300149524418334092446380372568685851696663868824998646727446085824968735500340929455906508454376113282321,244588337076025294740980892557662133527,575683852328292188957003349264077041346660725003496387581448876446420035913818993239613990802566942924231,1238647475693682331761230131646137971017267514092662493593320072079536893893570272975495165114671572786633,2971912550981695873928477023189095111852126912497898707738068169085592018772827596,21905774932366479032794878293679565,1595471651815824086181754016966977393485680878293196255,2341300877882869250991842300078456858648032,87771913553182574642352825376397031856823066744509545459997100371674736157852777756749213493769641441,281815159004974888111431009471082798563,47597786211129742954023791079514179385971375270424710660759475144480792038,1408686809527141189641547740096392736153838907719478436350723746541884309531271357106480865796116344638860095910194481747967237791227,8478225339786374160835568900534886487216467476917088276807461866535177119154806579395444131077628,83725451891460734567706980410120839501241921987394620103716192236250276825367169768846298697275859594461019971069,123349823621151862367755894147510214538721651189958755989078601138185386058139818141687294,10000216209459281085044904701145828694362475316140923806412706605430205690286784761002654180185407451795365375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1611040095995760607011503309293922533683090427349378015259090550914119181301630637910980261543424515792928832306584411484343641784367026580447314696811042657796959741603887003513299347282909528510727767087090083175573018035590227682261266281183733226176110435913817970605705368162057895430713150827407445653900445060651741362285395307265781434977902285264316885590036892410962281355578142355686246682015003898542390240893977913789895620601889200930289246636704383233230607591664858744307421118956214710418670095275702093392531427653293343812729953318812731409154098761291050176255354770038640559018479798446666228143087843002260108820947955175245121941001825267433082693575034228045733465717515956386871317090929910357739067987343975848695941070087098118531845281123335628559340035368759727474749785369020014227406686742357414930757400240953742001510036171083594090792519054951491472886897422378480313686117854294708903560863887381976737293248276876353734582203823733289024927215586170987954652342810077984851410967286872916039361830994343268129787109562617441497530016015439931687695875665577902663681929313911838279826348723033208889844639988252050677929803163503764197981476025864095597068922255100250734129093104806887182145019247389086440099760064766293520775527504549338426496504620520660985801608754660233764540523903453230396788896134641871984737552027626912215721593582365167875172538103591993512863746897773731049137619560693996006156841062629018083120736959914322177585092893236051862653728397100460998004723342360185615421398680961837973519176026969897336728321598675477692716573506880671900285807183704989652770337137890336871767115288526712149013908496068804649309954190220622266507737348826394274538336347380551994576077172812199807014376642968011018494150149262852662048425851768580032459830999730627492555045892360266272280650728594803035572314115963065381883459447664962629520351382211254040132843182143523259694959079737071350478283148054345954123471047561635748286489600766088480971151374908612524868380933590805007548348767268366038755401556228938519018429967384245422913602712437427277602481912283576940297643139261629628419447433404232652318614931841748303871144995328560654317088837600057887577117337256294992155382378758511315379690593533405385611149218641125181729192545738341142634304094645800603554855152791489450231029583403143431132156047052561748805729533999241189864068365310698544963044078115588091677237483262142202822012181591515066185672794606872875370600730653643844018601668995553038014747364632510008033266482728451682441799835840387512424153561617404156141601537795181529841927178519499469500540182576606461662100301005678819845671579867699397317007484227507073083729633685339468421933661507681578569954067755375389900527447653928721884063545052396409487487922366451133828074610805370282381806867038053669963000852490071727529957023479487266493751038454387532551354790050084725980838196364398339667896586420136784169889984223576784684125877883747764583514105186701)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [211377432825675580007910432589083615249996097666807906446243802036487832056745347437567491,38182514126311107825652937665333682742940953538300280299974998363092304801802098508369609610347722256678543007239,18323774274263979225500508025828595108268828772157089415089370190775553942755642345530040838266377,275034807086108365125515597220612577434271476671808005378475703534679841109965837610262079,568963797782518860868797275210462464563987482701370077089768312163859141512804960169096600695551996042866,591068275460043498745098583313539368407172745553277530802477259042673009849734960528561399285457862391361719217790579,30493768945597897317613854661716547567714981173138503351806238583400859392860794755269016045760765257185580380515393125588599,895966530140478284562002059085452620904612311385633502029394539879444654999275337748706509472171710553720,32534797560062344927824392198823593,492563259969057301261313654190952718892832093614629927900003109309181874339783885426190266352255452302794914156093098,4660951431434461404498649617350303069206848092031680626862909170583451399982327645750774199088500193221516998,45547598716581608416637306382556173937938442647797607228690842063572869978417620154542482795146953189180779372233,27098388731364037204315770993221322,67812282685950156415055920921025829408016581238591446884932855461333614843444115755714656644071956171,38182514126311107825652937665333682742940953538300280299974998363092304801803428060883948184647352846894843928268,41540920380103152616325102463524557,575683852328292180999588733095962550726679821916010006110820162833975039426238886397844675566382283333326,312791155722740595307748865354413529030172291385755896217395309258943484632555781135246857640341032390804174006230736,568963797782518876783140781034465496106362651636058855101509262495452393165959508207465852340199382687442,568963797782518860868797215921292947134130710937791971886912436980325435071112247626361947939131365629652,312791155722740595307748865354413529030172291385755896217395309258940561450858822193711266414769802306710654798634710,312791155722740595307748865354413529030172291385755896217395309258943484454133483999547673784435234872749966663720663,38182514126311107825652937665333682742940953538300280300171199704901852390003786419787080198720087873956580794072,38182514126311107825652937665333682742940953538300280300171199704901852390003787150003347159267111069077574098649,2562385147680690956761078704983355629815171411032112301826068217835767036347115282614511973211205836349642245365766921947,5366550819055079653474014778184113464870450023014615868497432977926177382539064606010342991762594316842283198366187888348,5255594769606032800012237001262109048395345477228985170680489177481892177941937618154230018635684852493100411167258549981,5366550819055079653474014778184113464870450023014615868497431571708248130450473763235972592409440774937611875587962543838,656327848222821855487348414605682401123602348177228396343313737012830895561302206374369060644986158439782462638890719,2562385147680690956761078704983355629815171411032112301812901971739306813263432600510568799421244405545607639239885954786,312791155722740595307748865354413529030172291385755896217395309258942388506327782958220464153545708541931010067111651,2562385147680690956761078704983355629815171411032112301812902373449265027936952428022035832723920599911243449088262381284,4660951431434461404498649617350303069206659367468295935055541792369666113501232638937151766618036875284291301,4660951431434461404498649617350303069206659367468295935079492151477276903076634084445456137500697600093953767,5366550819055079653474014778184113464870450023014615868497431571708263095496444486300100959679599691039286774407587012328,656327848222821855487348414605682401123602348177228396343313737012830895561302206374369060644987191601574575884836585,38182514126310560812824826003424082677222364366047148211959730653276361059746813974165571924486321058875659362026,38182514126311107825652937665333682742940953538300280701954750626957129718961776853305739359476146354941390331627,55317535860920754644657545665199815971821282051256217890833172505146859522894391279351470628427590993793628872428,4660951431434461404498649617350303069206659367468295935055541792369666113501232638937151766618036875284291311,4660951431434461404498649617350303069206659367468295935055541792369666113501151598434047503956442902998130417,38182514126311107825652937665333682742940953538300280701954750626957129718961777340192518244636508293283237175026,655096535529184528011964694602552913192193606325026351134940377405793104237852636424218683650946559492058811019140851,656327848222821855487348414605682401123602348177228396343313737012830895561302206374369060644986158565892049640464116,4660951431434461404498649617350303069206659367468295935055541792369666113500908120383493339891253719263715061,4660951431434461404498649617350303069206659367468295935079492151477276903076634005208829076229529768187502327,6752628889272553057209173054833961910622715094147487535502096252846552322462494902147322202717477639603461880,38182514126311107825652937665333682742940953538300280299974998363092304801797445561317538481186476468804062912249,4660951431434461404498649617350303069206659367468295984125335769892227748896701276038298261744879412436901626,2950292513300938333996276001039547084591593948883228478105486246405057211583160191326656799996956358821553120377545869142179333644027,312791155722740595307748869430475624577265248766748777231936422007205374826479920789624876736377156357339884327902972,43962784309699212521259129062884257504218726588535733194730970954769510606696000434418907372220827835238980435580270552391421,568963797782518864350059870789799221338950239963887445234913644856464889241195970116643020706079433662206,101234008057099672458616677354175660308297036358016341018295031090124771895665713361447089634306304580611968169471683815976681373347486998271,312791155722740595307748865354413529030172291385755897864908956016168574585588121408422804634903676351439340784688896,55317535860920754644657545665199815971821282051256217890833172505146859522894391279440604729845791480981173149442,4660951431434461404498649617350303069206659367468295935055545447149610058761866738169542193419654348148940547,2562385147680690956761078704983355629815171411032112301826068217835767036347159900440457137891396297524360408297250070276,312791155722740595307748865354413529030172291385755896217395309258943119257146448409517306719132853320049260023095045,94535326075080320251056721597209281097940199486903674909327289812763245293281012518249657997192285044214665026110615606231165819896557838087,360820050377097163539481546558573395019344094608640150299783594421248996213989644445284012110204536853304606321696061128276287241,33137992820758891805165951507135953070980476818453655271089599582827984782367657187121928699728768427301975860948495245614876,60277657795739090421960128685618895773638723783275152842458784389614653197985097842093024583151243185255314726731,493794572662694628736697374192589994177648425122162110536773292050973167857338514895018021278643383944377826319376226,271475857265476539812274016319372718232498365274822073674300699867240234609156280681958377371922473020612220932590398767596937080,60277694498437001409538435913534188762581738121714107580040015019723220478328119092729578675029623611805218742185,1211813468689460265216776056570872115534834336913747938707223707721553404663055182230535317241263656017834,8478221264221055459724974349654693532339981287240678852190232642248002345442087218203679206252460,2971912550208579012694474491542236161815725366269144152385543337035061918528446391,2562385147680690956761078704983355629815171411032112301812902373449262034781599174332859351577383196963619173947741937592,360832197310788122210877181317716019001751677324345970864035980104173988649999590834757433073024947702290666907342330722703744957,149240252119375916365618456852384614501382334161675913622216060571113400198322849063876953740573435412250437612535388791669548285757770276810,4045167602329156940161890297117781883486960280828569234772316199375266212737869706335891994829415170571562638959783813097,18217804213791005466161941193271109905823514423999585241776598445449667192576327772995342486658621622335067370318505823647280449624055807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3871145335101042858459208524875924411419838392577770272557187502868313803505919829236335902427211395705311985123520276968780974140998386436732310700097875479134542333369110814873204070952008559752462769654697421923576797738022102160294893118675626694948364674962231104715416322271452760201912470297228002597595381345674546531847219090731713677082284241132876961383979064874567412097048946854066352660784649875861689673112841346286317118810588364674108142089219459926217798823387629709941352047982880558131208475595215201406139839886413481904730989857551518892548625793910805386023832950249495217534619954245676378916493036903708202086511305908416400317474004221663366417853156324447190712087116345063483588379732516343443648809282989399867342114987158996078571756945048456545327936695209462886430477412546207541014102157822454158284358508707213344414681126241547364145480552085766483101942944209097119538700205100716627742826845456862404098803388559752853069099528811990155153441920190720626099146895790086863536607284061986817625026839833719413964467596942321719273828031997650630563971984694853369570591444988956419937305074249740714920504151914883687720906952806151250447091438404794900124038804996276989506064029802309414229571373561363737730879315481900236363990948273076775781143314206602177838756813534478553920844970631546763196457953640092133989427630000768302991362328290905835238427019372856733726171283893609963659749837134136844643208847023604879194738965310918305348475337708945301631373131225918520008519117629774046892489714917198916852641543231004089012934398051114126145132337307381272680163977164741418453175908563620422040804135185333696587626063797456184268757428495109903741755034185574187349659638492464245307491969027259841366565157306615913799341047411915155195697046518874577306818887302579864324915871898262941713203799242588795993343205468687110358907045799899225744528871602584038757978429080658081389691004046795956464267288182896311593867209223393061871385968686886834925800402964055391957216244387295043366912948626552293400208284049563845345412047170348891192476645539219315304263224740666061341006872522154017484393214587296670702045834700446361253565616388099752815503376964520078081883262105640649952882376068927770863355534051212818544210410646352307698598926980508389677510860173219089534504914898260315392767469628577464338784003042737412607397348362131510001767056580300456974523026905124523632809721642995836192857688865160688428693218503032967694553497686940368177267002672183256319164255388175695924128863511577041465636446863720543631822213001072223206950432389231394042929920536517219788634488976367681149778726468641839921013595456152661042110463534004759326889471634371604777143832040350388201879427070780149543279249857337663870713803582470185691205955498371000503571281621335332714828582777623131118313397224706653974044990425986245798935490600106994620062744377778943570588642186608116835938167508950088693502787189636781452413573804168690123379372190804861984146077623797431777259786332408216875786850788250125212711127209770348158891534644087891971548106866615087885115259588730086)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951431434461404498649617350303069206659367468295935079492151477276903076634005208828485897675219031662617,898207095201895988314749727928920027288229364645938585591849343365536520847668992202666858921333740380642,59181622807808409117155,898207095201895988314749727928920027220826202549794159200295374321862788299542840685904417289647048204779,3046560694211372717455024897091733546122902067726991361569650396091037472792284295573241874400821032767525488812498199021,20991059129800220317786757024763546145070751071413911413424330966972539057225904781772324664333363966582397760642825588941311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1222400204337948050911682237093527908350865364033767546767952335836477536709662766946309764747547580655668758687004817015982555800866825249382544493111398259636759126772944806790040155740827728064544916579440300978037599991967517126242432037168236052255165124371231631681312916113714858138849887778182689187075723077898194217027357225218416912286572564476890143730127867532835247325240792789425111931471854862434713953080284383463752877422661784808200867936551053861672536951508264920301085157952531812432449325887202545938992944320230253551097728408202247089461889506432572162203245631368789207563885043573679285664828539067986635647441448631928038462049814589830389920138572545938372185907854521927023732704470750914542789688310783269843238002223674359443573476472314873493913021620381291007742118702163054227212803788097189414158233163784919342117778931733680975115995610966572378253892279596829589852666939066426222826887951232057514673643361133724454801955729430981686424925822366664432129906577200921595123294554533177797914045109046027724210128054927806187472979749161256354479643395297366019204883452457500285374359859802297691352825661657591333832339173736735323689159510945425937738612911081318698324937830125022809778852916367214998261148939092707917976331024688035559604103944558080770817299037237722406730737649354452743888547464146661178115163054865098227033994375519514962331406719265417042395418030599075156646752634862427250812214084514085484034996304478979092700801224977867821602240063101915844447531374018914328792377371253732954608386988548510798134504948032146375005793814892523401798018881299949152627839832435336404731748674929260132308872238278757609630102892276963584433035183489363214610887409270493445156229291182973352232212623895553391616815150093289939139593684334226694768507117704189367365795717264149478801645045641366769684506992855669571102873907729286431534399873817197803714543990851447166517058655748818118220560330300762322035339562358241108405755707037842060663368373052827495414756849485307688057023490641855723208601589556710075244438481347640583132560198198373049428268181955471262539141772450406129405419732169193472298215650157173469069650777283667868881327828981377678553100028211971892817205694930411589293179418258805084626054585766411120363927319834737332605914373814125720379017751675414532183284910154615898404806801263551532085769630695143128714590657820126193680879248569794730138765184266624279129518587753557824240465070796207998705737672742104915424410601883106561914039642634216292099071078913804977828127446026848661666095094531500843829845980493773192172019951205177625999293178993450571681187392349425107922852121386647451751831895121841409199575430263816047175497371939359239282826919935432820251984050217682218422593840715353692473132296)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4660951431434461404498649617350303069206659367468295935055541792369666113500664711655162343594504561151287888,20991059129800220317842753104075197326782655829930538885059166391715113788528581521917100242243780551200491669690825700385457,2562385147680690956761078704983355629815267752764345322264991951449103666099328488092684470620396689414038355686612640434,160040076175800778963770977620307978762436163382639548465495714757200585246082759737084548107549162399270583111157315472256950476192845243062,2562385147680690956761078704983358613876169718919792495929911146800161912741845009070756487711941399908166958350283678392,312791155722740595307748865354413529030184051851116372346800775323376546990231351855815841732906106998282001856963257,312791155722740595307748865354413529030184051851116372346800775323376912365640684581545392654114286069036915571663546,2955837852689179963715432829407833251998466829499364317206012150452017206621696124246308984209417661631521357427747633389758593475267,38182514126311107825652937665333682742940953538300280300171199704901852390003785932979533104327368786977660969670,4660951431434461404498649738796764273140392024869325072328638197409640438981175257836088210996783855836439241,4660951431434461404498649617350303069206659367468295935079492151477276903076634084443037547847590205286621898,312791155722740595308950500661601002545127233006069774046699317923335914125682932845668281603447255117633964961014475,25802909280477644400438858844085563926623119297984154393249062527002161769887367439052,4660951431434461404498649617350307592556297647579531003861599004480254949102254392351552436447864712931156689,10055266896298256025759723055688130175168158367967734169506017768861624365790942024132126457273871885878272725,3339081188213405331126984490791123672916266959113545844751484186299380270976313294015040107998082555724266025718735020758,19536142111303806025850949416541501313500272378292366103519041840831235738086102130938935546398718592166992485760683157560143847859790551,568963797782527026917917557203447483187097130515944716803097743888193511068055131126515233477194948911832,312791155722760753558643079775195827153679996225527174136127997329276336529512222733996965563948148324433262534566617,568963797782527026916339116496432944752265546391021486023372480503625262432585793929503376003944715232078,82372746414475313363023655251025968806048453469450032064024653425155313850754247921739679808215565331473646068563,38133128897534620452414878149976920,1723345525675856762933772133216,34401264526974030852446775298761572,65538393181152476852432580142731216692819883165959936878619661644987027789648441195440197508121894448572458443621,69453588596499881215373420973871694046360970914835939211590681179696778159024054649291974140728812390,1408686132357721332476388239818949715762439362509603424509276297878671367366329022023821741300706342521528380936378447377760270787434,20991059129800220317853958663211640416947186543387082521528368061898786014561727528296459183742134134236288406615258547987308,291097155236852063310825150870688460262244276430172560567682475613368697488660027939154181437339398848925722649288380885349016429,38182514126314388768660842945986892107215176472671304987276949618901142719006122276289928245225806015013612266352,4842031312568676346200157431409637238991670260344744485191181152443560416516762802810284294377530477703949397032521802612,36672854840491326939725688106951543,324943220838912792929960516698733463759744018873007528042774220104731505282164342750220215556122650106572873896598672522600358776,291111202706453293947144589074574230239269425145791512114783380754803009471567392397028833513629037304495978816062799311045501818,38182514126311107825652938660223092930089441106032659894013805557032964607460771603520258100423074413324833760123,522137911796969176323333156002070232786675179697562627572048138940275046579556680730796818907930339790693302442664828,205446963250314858728334738702608716372401211527783252960592584350472795889492674453151744070226762881245326599079692135033755498309157495677,4842031312568676346200157297881916556578083380139881499422659362336813000772292382452620173945128060346446127283428238206,38182514126311107825652938660223092925566091656454074377208011477634271232238363775600248729958141683155498804095,8277866538812274953009755971804910816408274073982608698532696636219597152171754631353692996248448,1010488718297882095338728469415738346965683877515088533893993361581187233470342091982540907393,164838389302217861320917777470398571395,140908553266146527034767212582505194372,3268310416200407090720854352776,34401264517302033945717974477579146,171958756391323404843988074250230430906627884005547748557908317869826651717885926996811581763043661662796138620123413754604004238,291111202706453293947034501141006907055496723328137246426013866385311522591264547443781172882271328791703137236368734318474929041,774433391207057983496656663324338430754326114196714904857209158183227162659794920171412484778122264176752175944639917443985385472472883348480915,774433391207057983496656663324338430754296996694814180514123961325459858164171798371229220755888142405574988081909457503516188009906513750631317,2562385147680690956761078704983355629815171411032112301812902373449262034781599174332859351577383196963619193738951238550,137331726460516693814566485387525551065600116882193439140076645371172962956823237189412095612486990423350009014851382369031074414338697700249,11062432868255598317423540472862642655735325598,453161253772662822049034614089316892478215222800681608199389008367873792159208938459922701718792406201573963097809824,19310735824332876508031026382447522,568963797782527026916339064617957469794469927683048218244824097226592292245119835627389906282802149696421,60669120781149981170811736658143068284333162174370542426104742,195416880732117629594675019385845949351,203945041864760473375922766393095412345341253321077235349261838774578251171228586705984908446646956617755707150607429132094116936164623623083,925250872783185060982919143516707579507048104633289769910791276877873680397588116486675293506117733153433063352712053038261185174235656515034537490636710841,214361372244131583885606843917932875075926240569249862952084469004062234114846356180575165,1408686132357721332481649709179921493682141070899556951758444329869529672618871234831368675199524701747803778761024097655963707876299,36835223056042077820277477251261388,3186981901060069659763736572058584710791366147876033329094503424812291202984715215,239227534064603726890328072062228770676864916671923594911191879231519984610289187955155920,69453588596499881215373420973871694046358158699695705399744835382247956298291916027881600778445628371,312791155722740595307748869430475624577265250202352458930682687322887068850793257935279841615399748804432772951286757,147044322457245511196853067454370758696086726544425322713742115143717263657972590688644118618615550223637165736332613321295164882867093387692179670683620223582984307726084961822106670642340863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16551227702405622274956043824945551265743797752319440836207863592238213625341188102845107171791153444244185714864088476823180509797140273956080115037231890916704678672700259690458729360264372017143007163097597173389994021468847951226372222298383250602370732409213808139253281632458648590527853739556588597096306677225241038000722692436846638088907197088229678836459714581137773830942623420486342909902681346946301070411255714415328372921788431833412990863276110250732845771843122390878465653119036098236755660330969547653728860039340921866340812205871231302694688027324304788484517424131707232736604276752631672728554152188770280517241096536454438639607399713971581520685731243201224580063105105272445512687631540424806994875186138323657525771283933309266821679727906322520212903406483877227860426148818190785430158690079680989080581419588037128349878166152713558286370277761957946686646996488465027304545373374648859230410139791686033403312382670226898431897945243690618159455384118070534465445103274070304380209344213576425442664993158311271396815174697778092966747550662718814570215071254412111047396847738969343414487135352903743194670504461628181688626211962211797844621817639578920298315930063663826186039381920078620376107862916111655884569520840034360399173884214145743187018437842026127842165983947199869667497455785754295411732775650485238419695925350731038519230779402167231655896123886449000177579265643000683102542314705126224634558188611181993138444605133167182215406423637292448691780706587319164939158502040647510458914352593425383496925795221438202863371961498458022160645355947392387126413356059422857447810058687850151694213835489206013020779931127706160266315033541879141544944573852039210173092240910303122699898092397015884590247707269596054659463568785161862083399219184887079700669164481445380136353307823528632647667820401399796040876396850873714495179914628360769896153282413459860560222863258699228895273081181285014012806250959094539964005640111279430376586854078658080590110451346188380582829835014978609486304196503730518908000131220349919685084113679687393390348157620026599572947790369100416574282859293647476210415248489491645364378040259441957678994391327575993354520154761493056704788590027763957042896632810647637236325888331937131409427456187834400835887345096520614121639579623119084708371160853381652434558056083544135062860344399960535828593138816498687843602960870389173795868398784116813271423732930312283859184788248174455250169368365314730958220883161517994386882864320628780936810950509523443744950630802047044649691253602995414942749793593079177204717883818698763451630482468368740495078220484700766856179714642633878172042200364118489049991685283901707590107303720137511250925997857242928356010767250113110106919499312286060713274094992797625137009083585707496388347039775699555366973440305224684845150856975584241201669759796058169124124846234673749095468060480025547994332266750725414913266303188024842980784975408766876494977566694209533024788924398200454498780665561707306826616601147995458261692943752419891874112749072087374390110381475826765428029780453596426199066958793862487401271686434726566429883587221185080164469787033450037704584993392135833368803216242722428567920991346561369457885069732189849650867108821)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221264221176906173513302474572027143329919396448413054789475372064977818837405747265719608828]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 509 s10 9216 (Replay.Compact.unpack 509 9216 5390118582045200220274519982870074287642496733087765990754645535093702533300591453935236232563775073289257682835560116222750156373840746885018312943617576953575389390048281847191070612790060711725331791122444395613162964048239049956125134317421570975583717938688945502999599922521418050869588491914518289849100569683575949975081645909966650467521807632011639333336538927537761444982993257612100387524308311823268159306744813109501667014884184290359584582932919243560118589524317437571625146198930053733569291189459847054871656343907890637223553814943486964418172952094338342914967890174289748801683940130233139493114102307250126161023380663000504128476745079519447282707576754007572147916967307736510884459191259100951693503400669530296854873628288771149699080142421038010579164198425319022563335167177061247504690001433518315226943232526735872781563431926756861777794253302593235454877605192464350933174130742330113509878607235618781289016238792227986134845571284451688051439368238868601445774719391600806183846405797625584699842249734317260984849160635748702734053432370462688949102307630302351975310724647605425727224529934473727102828286954584300426184090637546997474234435653816525165647912985854499901394802134034704623589027834000169083582260770711367902742725776389865886419619047467213483220571330238926805480341002369921811901453724066442855129651161351650181268849976817877353026981155137980933364235347065234559971769455575284302943014329416709186603396001584408095302207467866355821730096401663456503796435843856507082252518420179581243033877498818332381854857597527067665016993594481053899607087397506069563286021466665083778026610261735637381677473889827970897421504394236264582082123600670772559784393409493021371314816437630991979924494519348889399108123646995369350599066590452706222960292484539340011018286725447568607754032343473904981540958492846442642540916854120920395310735744490257195389096473734115074958290410368633906375085887661598729677625517252393719597177523244705412936011894829333641727029335051971685137123673189981149734392908403608654980194240731923948346354328748474501859533097648758244012333059603718442744753682610844562475905810994152589894953972507614909389382095459220124397511256686423754733907364160299777195532439166367145835506729640316854346671424937616090996529219629421231405852927589633741121058559339178291028909409185167415134250927931208870495906241938439043752617045881247646636170114270507771654905125167362890878236122451043518623020184595735127290607647390717322586993985225614999044110268126949302056279849050177170047552361355069600892007477149258790906184023483194916814194282834404868314695798861867341076544387225742873521290558783880028697736647973093365428631117894838125172)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838216177913022771334325848080443977757712458066374250785509372315566088 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9724
  rw [show get s11 9724 = 33018838216177913022771334325848080443977757712458066374250785509372315566088 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838216177913022771334325848080443977757712458066374250785509372315566088)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838216177913022771334325848080443977757712458066374250785509372315566088 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838216177913022771334325848080443977757712458066374250785509372315566088 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b56,b61,b63,b64,b65,b76,b77,b84,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b56 b61 b63 b64 b65 b76 b77 b84 b86 b91 b112 b113 b124 b125 b127
