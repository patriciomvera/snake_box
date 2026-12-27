import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 4374799) (.fork (leaf 9346855575561) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 4325655) (.fork (leaf 18143619768341) (leaf 84114854322197)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 53332286906393)) (.fork (leaf 4276505) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129505521691) (leaf 51129237069837))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 53328528793617) (leaf 18143888220177)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 4358439))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 96210421899279) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98409982107699))) (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902)) (.fork (leaf 4210999) (.fork (leaf 31339772813337) (leaf 772530199529286403885105479704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20, 12, 60, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374841) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 68723570860077))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4276551) (.fork (leaf 57730333745221) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 51132458688581)))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 51132995510293)) (.fork (leaf 53332555800661) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 53332287348809) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 70926889394269) (leaf 4391261)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332555800609))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801751244899)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454227529)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4276585) (leaf 67627415068771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 70927023824959) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69826975227999))))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023743073) (leaf 70926889525345)) (.fork (leaf 80823031193603) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 4571525) (leaf 91818415939715)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 92919001325703)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 101716168220809) (.fork (leaf 128106594902153) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 113811198697607) (leaf 131405532487823)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525703317)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253)) (.fork (leaf 4522389) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 88520954912905)))) (.fork (.fork (leaf 119307817394313) (leaf 88520954814489)) (.fork (leaf 101715631349785) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421577486363) (leaf 102814740275227))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 106113677910169)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 92919941079177)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 105015105904807)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 105015105871919)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 106114751766697) (.fork (leaf 1074605100974805312646807699506) (leaf 1074588175865747748049430659122)))) (.fork (.fork (leaf 4522419) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 136901614182553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 141300197744829))) (.fork (.fork (leaf 141300197744801) (leaf 141300197728417)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 117111747322053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 122609976598727) (.fork (leaf 114912455614661) (leaf 1129071441495734758279226654792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 114912858317003) (leaf 130305886871749)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 114912858300615) (.fork (leaf 122609573945543) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 4407759)))) (.fork (.fork (leaf 114912858317001) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068375)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766869)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 136904835670185) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 4530727) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 136905640812661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775440087) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4555255) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956299993) (leaf 141303956283609)))) (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751809))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4489729)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 100615582048281) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 26 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 15033589856) (leaf 16644202616))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 15033172003)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 32 1 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 117661435084876)))) (.fork (.fork (leaf 123158993305676) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 123159664394326)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 2891787)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3481739))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 2236563) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (leaf 2547859) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 2891923) (leaf 3022995)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2482211) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322145326) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 23019765806)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 33891401774))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28791177268)))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33891450932) (leaf 34159886388)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 38 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 20335476790)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 28522758198)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3481795)) (.fork (leaf 3514563) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))))) (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 18322358344) (leaf 20335624264)))) (.fork (.fork (leaf 20738277448) (leaf 22080454728)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 28522905672)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 21 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30938824776) (leaf 31475695688))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20872527948))))) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 22080503886)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (leaf 28522954830))) (.fork (.fork (leaf 28925608014) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 22080553044) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 18322473046))) (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 47 0 7 0 (by decide)),⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872691808) (leaf 22080651360)) (.fork (leaf 24765005920) (leaf 27449360480))) (.fork (.fork (leaf 28523102304) (leaf 29328408672)) (.fork (leaf 30133715040) (.fork (leaf 30670585952) (leaf 30939021408))))) (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 20872888440)))) (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 28523298936)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩,⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 31 1 (by decide)),⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28791734392) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 30133911672))) (.fork (.fork (leaf 30670782584) (leaf 30939218040)) (.fork (leaf 31073435768) (.fork (leaf 18322784380) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31476121724) (leaf 33892040828)) (.fork (leaf 46574649350) (.fork (leaf 7586487) (leaf 7881631))))) (.fork (.fork (.fork (leaf 46843117578) (leaf 67116753595)) (.fork (leaf 46977351692) (.fork (leaf 69667201725) (leaf 8799247)))) (.fork (.fork (leaf 9094195) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 9700477) (leaf 9995425)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(missingC h 2 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩,⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 48051224604) (leaf 89265382093))) (.fork (.fork (leaf 48185458718) (leaf 91815830223)) (.fork (leaf 11502937) (.fork (leaf 48453926946) (leaf 96782492371))))) (.fork (.fork (.fork (leaf 12109219) (leaf 48722395174)) (.fork (leaf 101749154519) (.fork (leaf 12715501) (leaf 48990863402)))) (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (.fork (leaf 49393565744) (leaf 114098692833)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩,⟨(missingC h 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))⟩⟩,⟨⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),⟨(missingC h 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide)),(missingC h 18 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),⟨(missingC h 23 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 49527799858) (leaf 116649140963)) (.fork (leaf 14534347) (leaf 14829295))) (.fork (.fork (leaf 15124243) (leaf 15419191)) (.fork (leaf 50198970428) (.fork (leaf 128864445165) (leaf 16025473))))) (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 16926703) (leaf 17221651)))) (.fork (.fork (leaf 17516599) (leaf 17811547)) (.fork (leaf 18106495) (.fork (leaf 18401443) (leaf 18696391)))))) :=
  ⟨⟨⟨⟨(missingC h 24 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 11 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide) (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18991339) (leaf 19286287)) (.fork (leaf 19581235) (leaf 52078248024))) (.fork (.fork (leaf 19876183) (leaf 162959909641)) (.fork (leaf 20171131) (.fork (leaf 20187517) (leaf 52346716252))))) (.fork (.fork (.fork (leaf 20482465) (leaf 167792337677)) (.fork (leaf 20777413) (.fork (leaf 21072361) (leaf 21367309)))) (.fork (.fork (leaf 52883652708) (leaf 177591427861)) (.fork (leaf 53017886822) (.fork (leaf 21973591) (leaf 180141875991)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),(missingC h 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 49 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide))⟩,⟨(missingC h 50 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22268539) (leaf 22284925)) (.fork (leaf 53286355050) (leaf 22579873))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 189940966175) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide))⟩,⟨(missingC h 52 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,⟨(missingC h 54 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 61 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 4374799) (.fork (leaf 9346855575561) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 4325655) (.fork (leaf 18143619768341) (leaf 84114854322197)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 53332286906393)) (.fork (leaf 4276505) (leaf 85214231765019))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129505521691) (leaf 51129237069837))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 53328528793617) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 4358439))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 96210421899279) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98409982107699))) (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902)) (.fork (leaf 4210999) (.fork (leaf 31339772813337) (leaf 772530199529286403885105479704))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374841) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 68723570860077))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4276551) (.fork (leaf 57730333745221) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 51132458688581)))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 51132995510293)) (.fork (leaf 53332555800661) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 53332287348809) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 70926889394269) (leaf 4391261)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332555800609))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454227529)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4276585) (leaf 67627415068771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 70927023824959) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69826975227999))))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023743073) (leaf 70926889525345)) (.fork (leaf 80823031193603) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 4571525) (leaf 91818415939715)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 101716168220809) (.fork (leaf 128106594902153) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 113811198697607) (leaf 131405532487823)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253)) (.fork (leaf 4522389) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 88520954912905)))) (.fork (.fork (leaf 119307817394313) (leaf 88520954814489)) (.fork (leaf 101715631349785) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421577486363) (leaf 102814740275227))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 106113677910169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 92919941079177)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 105015105904807)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 105015105871919)))))) (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 106114751766697) (.fork (leaf 1074605100974805312646807699506) (leaf 1074588175865747748049430659122)))) (.fork (.fork (leaf 4522419) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 136901614182553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 141300197744829))) (.fork (.fork (leaf 141300197744801) (leaf 141300197728417)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 122609976598727) (.fork (leaf 114912455614661) (leaf 1129071441495734758279226654792))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 114912858317003) (leaf 130305886871749)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 114912858300615) (.fork (leaf 122609573945543) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 4407759)))) (.fork (.fork (leaf 114912858317001) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068375)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766869)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 136904835670185) (leaf 130307900154029)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 4530727) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 136905640812661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775440087) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4555255) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956299993) (leaf 141303956283609)))) (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751809))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4489729)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 100615582048281) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 15033589856) (leaf 16644202616))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 117661435084876)))) (.fork (.fork (leaf 123158993305676) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 123159664394326)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 2891787)))))) (.fork (.fork (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3481739))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 2236563) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (leaf 2547859) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 2891923) (leaf 3022995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2482211) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811)))))) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322145326) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 23019765806)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 33891401774))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28791177268)))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33891450932) (leaf 34159886388)))))) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 20335476790)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 28522758198)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3481795)) (.fork (leaf 3514563) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))))) (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 18322358344) (leaf 20335624264)))) (.fork (.fork (leaf 20738277448) (leaf 22080454728)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 28522905672)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30938824776) (leaf 31475695688))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20872527948))))) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 22080503886))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (leaf 28522954830))) (.fork (.fork (leaf 28925608014) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 22080553044) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 18322473046))) (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080)))))) (.fork (.fork (.fork (.fork (leaf 20872691808) (leaf 22080651360)) (.fork (leaf 24765005920) (leaf 27449360480))) (.fork (.fork (leaf 28523102304) (leaf 29328408672)) (.fork (leaf 30133715040) (.fork (leaf 30670585952) (leaf 30939021408))))) (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 20872888440)))) (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 28523298936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28791734392) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 30133911672))) (.fork (.fork (leaf 30670782584) (leaf 30939218040)) (.fork (leaf 31073435768) (.fork (leaf 18322784380) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892)))))) (.fork (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31476121724) (leaf 33892040828)) (.fork (leaf 46574649350) (.fork (leaf 7586487) (leaf 7881631))))) (.fork (.fork (.fork (leaf 46843117578) (leaf 67116753595)) (.fork (leaf 46977351692) (.fork (leaf 69667201725) (leaf 8799247)))) (.fork (.fork (leaf 9094195) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 9700477) (leaf 9995425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 48051224604) (leaf 89265382093))) (.fork (.fork (leaf 48185458718) (leaf 91815830223)) (.fork (leaf 11502937) (.fork (leaf 48453926946) (leaf 96782492371))))) (.fork (.fork (.fork (leaf 12109219) (leaf 48722395174)) (.fork (leaf 101749154519) (.fork (leaf 12715501) (leaf 48990863402)))) (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (.fork (leaf 49393565744) (leaf 114098692833)))))) (.fork (.fork (.fork (.fork (leaf 49527799858) (leaf 116649140963)) (.fork (leaf 14534347) (leaf 14829295))) (.fork (.fork (leaf 15124243) (leaf 15419191)) (.fork (leaf 50198970428) (.fork (leaf 128864445165) (leaf 16025473))))) (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 16926703) (leaf 17221651)))) (.fork (.fork (leaf 17516599) (leaf 17811547)) (.fork (leaf 18106495) (.fork (leaf 18401443) (leaf 18696391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18991339) (leaf 19286287)) (.fork (leaf 19581235) (leaf 52078248024))) (.fork (.fork (leaf 19876183) (leaf 162959909641)) (.fork (leaf 20171131) (.fork (leaf 20187517) (leaf 52346716252))))) (.fork (.fork (.fork (leaf 20482465) (leaf 167792337677)) (.fork (leaf 20777413) (.fork (leaf 21072361) (leaf 21367309)))) (.fork (.fork (leaf 52883652708) (leaf 177591427861)) (.fork (leaf 53017886822) (.fork (leaf 21973591) (leaf 180141875991)))))) (.fork (.fork (.fork (.fork (leaf 22268539) (leaf 22284925)) (.fork (leaf 53286355050) (leaf 22579873))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 189940966175) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,29856945013238511299420266272559131,170826000649884076161722269654402371616,6106159710532670938740824120953517701302193198902977007657,2416720113589386319141960028210,244597423605448176702958263867608043572,29858083935002714665165517558812729,5713813913672333469611436988908159493213795103131765870650,1644360053834124907879560590187592116539451,26611551472501694385986224773140542,1911588589766211018007340781637,3644649027684030516660369002566,20852812937402332620132219920748618,305741587804228498985678562294759821407,1050918905173635235550242280267536661909667,43974660955555465882030788471492822,817949479127,93912587303675148513838618732678661372210677453027,90989360907207869567052755213794230021986399555823,252573765106094788093570493781053444345,1860286778979337699023613422224562112682850402431375610113362954644782865478881533,180786690887054981592196098807461843198,13063327776339870628582191630913794,2795589178279578608743152335584827031729545696354209435918,43567507215594198805125342282715408,128285999166703519964845377171729322259,766332547519645359486763821092092500683486326086963486,20203458987565664189559851069346144,2466242550864079988654623822182,421295773370613885299240880450546319477422614936465505755150913918,1980881787940040924049445228928,77833749481918643989487429417756324531975083299207,1393963411845533490945449644378589418361254,1355826527523958630902238127194601291289004,51427706686324176493350459983119993995390011595059018532164024,128285836808391485542111762608154907080,1673879920460074386534727061961,1980944660789668224735746724298,37931063882820689334771,93911471983266395199691644350387208784149491388923,3763488851832612090560235606525,69453655358316969541297294889592202241534767718334226366768387206862081890432586873186763608300818943]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19982201923117900060202963996909271461586525003076856742315454854815992752074270192382372498037998760803953269692155097161385041646282973976932411930574863037181077975651568149208652099325785232056108134111242634844644617810363637612847403590661018081037751257717769328049213449807748074498401891312141269276412987155085804736332440972734497196569828968443921972462114747251824586244215131701245696262618741595570641530533917148029112909679217959836826836177647240712994780699990491645364366104338477277685624360334931607404567858378338993673150779168204844935167773380614428925822365585806770846442331817531987702748612268725813202155119756464993350290957755911310387774087327622079380960004505117564632983680733250741561019034813510516140995108879026010300480249902982972008631062982401224245441567002777104248392831956764972948222877845611307352036960997734016387078084638206960744250104225364135140732950393579985358303838243658570514283756440304463135871293057165742517472554629112604889158411378912974783900606757175371270199746747150482508262453869029459902071648903972323764857699978390781364022203037324571040198130871455585128934425501766632264042891842072255444862608950341180907694169713313321585635775142438826159329613093638809224794993909920285950855478964032222126565859134121867392987395777127292375301587524462789503802390066021472922366416472811467436036402466643497031230597487204587509965726381281992723807417427760322571741130428963395107951714071639780330517823926178017375784105598699036363292922559259864732975081615082611714991203028770685676046102496673283708581837609716598208600095673939233081556343890337399915847339280145154001505840793450555889454834276757837203617247280864205682488615165777506202615366138092446790434603597957833706090776422962892844103397138978413638588775820779839173980230974723089774834538120713801087119068490971075796326794552027994486433259766148512591358077307529804007999410979016607234087587940769624209116650724181306491976718543532531931427836271769893435419415294882934632805609718775159639061285106700771896242239369745013205056134163796421111581108500283434701492398392321996743354654939538357022088618584997663686583238526639909541011750790784679158516244903129676007693420789413916903681836129715737436347203405065182813139253378127349765308794219269381782657349335943560365243233613149228470037966826756258544146538228919897808222493094408024347019679849180573954573771436807523023533421412929486740563641921683679926513503256245511619210054041604587216714627679389302596995916835260682872944536650230372428608055629213767320470970806907222333326358293610304894376622206524411340458737071356665333534743244808918476154882942139482983481541120786043363862129272209292140568369149240411340291100890669489163024256572419840674579329178022810764977900019850402588111205744430135650252353758199717009374591492187124509943137250792329197828050942)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [414711545331751085820804517702183486914367729239046551644952498710,2341300876828104719811335405163223560131095,19180040270022906191279623248289334568771031577,32886730854116157514563312765433374896712696566335,19148773684541030604878531298235078,25151990491887668129870123727786729,568963797081644042623981758118139894859837988409809466708333734970089089850211452803042177348237567038425,128284214037367086324427679013889151964,4660951425692828090889260181555720769970173722675729176050384503395938553568337125615784804746848857713906657,334986226631124635566015799560618382306,2582562669543299836012333227772893585746841981658406055157276384646924975820071222602377884162716854365593414528514757609,1845472631986290077983518209544514178366187793373639575884591887895326852165440511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1175908394134823274413940011723014766514572641521194567902799754256342931164906001003735537719425023571244038905079085946014880952917021166643493835406508210786657125415104129285953322657733091676838619941310243388699387467161635398407297619108148228353707938640027021513220127689592043093787759883338329436542416780196286333492774028090468286452228303729271898773867727191305787783719667238769462362795197653372627962360040849223904282139941916256541392267824700503323202353918854265359493276498344700632620525537288364085714162047090331204962165246011621066116802589569345610808404810430036090285882370688369102131178918987711094925602734244248152102173415839459756404375467634859047143594900572991803111426942998875635081795081412402759055295591267486742927007207974386835983247379594437660119242769766154299472417076229891723992387847033968979331110276938145206762821454934956669597186444728216095934549667068248911309728473383836014377764754287892204826689577016462673205306776724988949883137449884512800060576405589075462910232689003353811617025466386691268776958585333662268579795557765637404764555003734170712987232917301590314585537846890388350349726629834329052347927260098405500060803500458653787215068658995267565373930790185750712248951533929718477421251453660268411952992803070366375609240495326831547228009350536312815566605251473977635509693995883834076178085043556196641733732260686315085332246138540190130261006020595819551207117796372702815388030520810172047488441837964937834616252132199799407826994969461560217278395115041569851341589786239896086819245599903921014124018622999113896947046620964286736276704429506490455228903814420894557706903411673599165038702386087224392789720454453363824792518650007647972915873838447255868963166643955862289256000330430879941951292948228265951888199688740101808989158000445002550990587222020684341402824624716058982582640138267950505078785835166547383015699462673187035449318890218782195881913322849761809810711953554606743121262691795846982950827560693453670864940071989621363317175083191103525414845175927158388914942561538403294602742960954263780203836361107822901072428898664730371046614586221700766806261270072322296700820154428445907178005273055711434683370798684402978001788946397318447341019067124345311562392830256547391945532944351221426950739120655190500640171977407302789985220292573484558841406401032744363365876166888276056161918276587258770177894571603041448100214975024350367880654286080424832402157969613108856464957208358580449355344872669506286376270060164057494431947555509917582272229192363030446477065124852100221138949575652125216512624198438033466073005434471714128751731152950239913350852077138108562518360582522428320174774180327029132898955597169418998198912276957908373233615050)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226591506927531424742891830646141,289791500574969112473477099017311229310,43567269502090665129625028923594112,252573765581478272060221599536183154050,233962301535226727747133575536386151812,180786691055414826934773596026428462469,233962301555033768375663631139632321927,34400878286054996355003299541554570,334986226631124635566015735788138665355,3644650234838908657026756777358,19982861662626053416401790695795479808386798992,281815159004971260743622292214492960146,337644439194149424428049649083057313173,3644650234838908665822849799574,24989711405599679413259709092337048,147387618713,42269670743487100654289191162680732,29856974738307892383682901658998173,146314007969,139865003426,149533529507,146311648678,146312697255,281811264772426257750606996552715343273,24990355211791360266338923818128811,1287211731688800043706501192404475069912759643485246893,3288099320137791868688260273582,3288099321908733349556975441327,2991094064391856910206391096753,3268289863133344097525284804018,233962301564917945434128989302559872435,233962301564951795799709967101868381621,34401264525765547754731697400452538,209004190203027195483829063202642501465242642108880671530757199291,26936109646286007343011323707790780,43162096766047774152942870219265469,2896553964591018391556215411051490582795710,24989711368122979023220606944548288,2308641084901010426155525582032168899843521,751328401830199965595201289394025873053751355124291010,244597423605431251298635693903765214659,220668398865760987745790957904384792005,43242750948432238402841872903017927,180786690857339584946068513693184038344,144701560265,29858083935000943687662457752917451,33385888809052078441724155371388655535714491849848320250722626323270843752736057234601160498866313131542377466707573223822796,33551152801249640591466613687947953498965357762031136201340649171341581326194517501550850787319621954275391791795714046137805,193033354683354579532452529645328300915864384703297805137418670046526018334055045008352937953661654478,35864848692017765343744144377278456221869741820806365096439364796249729834104424198416276583240180224463977456930779918603727,35864848692015510687751280712632562588285445815278893431116036730022264459405974135920166731244674240597853693744143203931600,4135947361528901964227481728645819021663433442406951004415224171155847005924402709094240933894286223886259163925139527121,3893861435458254283940677554043222697569282685287706426517810587096939452245041581756341612245009020429752592363782510034,29856945013239396743135804331038163,29856964834787577866453521574303189,297767842154862020708585894520412968407,29856945013238511299349896722159064,94535326041813022784405189888666919284816651865784948583388430329470708470708130730708237750176272521126981901207746493145244699978587280858,138792768987,244597423605431250413191978365706737117,2003742094175831478059071972453712238384609,1408686131861999970442133991251386388105707888836392453228909825289506849073369467522360384759068906350491440185412272797891216643555,2341300878207387803441047987334787848639975,2911758289621937579575088453096,233962301564954213651421275946368669162,29856945013238511299404873109771755,1408686130622419145043691722124976593656678041890815597097307039417240593028220235438913761219280569673192457570575899504946823927277,180786691213871151963536491380830639598,289791500822561956476607493682885170671,311059148824479106845913790120268010992,244597424051106590845695162835050862066,34887794776707811614253449079100916,42594189297145527381072347183257078,2504646385162247045344412018594736892188153,29856974723800339286011030179059194,5618723658711619005937404813467109535500453351591601819853915079161200168514103473481612531818851087521703539267453687291,44542568424457712653901311507502589,200727545010123037155373195676716570110,2753282619418823563321563878911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17416571756217232393942382917069717223100192504826746823959384162963815716641365790119385902522314572924148013299262210445692380183269320450264301418580891136421098126549048930168881430258244513280283328172495567914046387405246467648743219602087721719842030514454022502822772743720531746152314733277283027246365555972333225330673676504422780234623384183941569629830452898186314181762480455915940525147903847431281115463822261265436485344416810688199327756530815567067680331658484379068143209440507910291295954603046402612025473603738841607284890464862529491420091623206414571829099546325669075027353328502997388206449681484618819982651373834890954300726721031615451665454058946606221114261898383072958983430287247916744649314219480388824547991140959136568907854400111688137892940060222771226638357641508546140191723950588863787526154544365538815521761168327661844657747907346552455187118794649695991379315056795387303826605129317622574218507471599219571879932102708315335134727754031660958948618770146148752580944443137731301292579613165547395779543640463932949132338193785876154870459179960306585898466861371879248627360462817033110826150711905833390855938926217565371946958886454752031316124034167123839934135654847538364278265587850878637296189853648026034085515483409191880043141999124957929882339190246843851987630921018975482507936327266046095062437785013259586401438186713691970469751079516632810760192685635561839033096505987561339085780513644326282719705538228312473446880096826860073103675704487023700625399488958923556666853050461772004440475092374056676254563859004988534465978213134640230873372002752951705926168669575060814850352455951157675618637289519138733325147849928805778845670095543588565793964631304900151553289305707825688754348293760124671903833596578658064771426345447427074597882993107095703827128590121870026526314866945120628572963996799125882410994969484960649437682844744951065356593848734823299509901792935431466714360296389219459597737905625365766544001605100411152566654620415757261121795223531580617161806836845372187302057891448680057825910230916045152321479373390183168051183498178905012437985007194292332391583373220459191499141378392792751621939831935539913533295050009523775970622849296798810352611077020839941239913631223258579014742298948103755785665899308059567728809676830320557996048601957475743929391343661345353392427211957555092294930515220385844171364192706513117328569827687950221146523300447947961399942648235919940449494610083053256320502744965756147670153516434920646589889818275216566673759656725367990405624667757265454160214372302922037746594247991209015894261151746889457854788187329861987495893007678560640630291376411276283931172585781540482923623934946033097383139564418120922126301333348418101258755480352133939423123391672384866617191809914523019941549306599703445965344529657412876476552447061719694714391999210531371260934106828680078095105888836767856323034139122008685031741506457405664769516417564509791404361779770996543993820429225808335469748736575377011553448903654758333637397774882971965133074079312911932788356141196035233812727203797)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41945152189828673927506035142104576,2733473160643470340087429076484,200727545010068633427437175704557557254,5538028350021403112510657339342015414427650045565688585077956974269304930326077186149436114528846780289331565143305328136,2911758290802529200292499756553,4476666848432088471460024292874,380176407275923842260080016913644009504578146004178454,5497680695676295165803845354506782314766989231594236841259517191206579150347346307824717975663108908432536227270143088152,34401264537855543892709526683784731,2115496342394401,297997407779,346857444901,495590020652,564317885998,583647598127,612642166320,631971878449,651301590578,671168239157,700161627702,739896104506,779092465212,798422177341,6621326672270910,42837340469862738669863241236420165,43486615319706200879726026239841862,5527941436435126125838875657303692610169290471353954304300501480541039864667856165574284132146860523644675717566698722891,5568289090780234072552249394366239670705692124366910921688480532986987483761869309240372340791862677260861704628772902476,45110475893359959425771834543511117,45434994447018386152554990564087374,50986810552840820303,49653582334344369744,138791065169,138791327314,138792375891,138791851604,138791982677,138792244822,138793686615,41944676733798531495709248820713048,41944914447302065171209562179835481,139867362906,139863955036,139865724509,139865790046,42269195287456958222492404841289311,42269433000960491897992718200411744,145237448289,145238234722,145238759011,5457333041331187219083909865216921293354846739539775350301998869377409692138050898817259697238842473056959591019156969060,5457333041331187219090471617444235254230587578581280223871538138760631531253333164158629767018106754816350240208068908645,5497680695676295165797283602279468353891248392552731967689977921823357311232064042483347905883844626673145578081231148647,44218049870799285927118155486926440,1255007116998648201488963178,43744138338774029931,45041333362205005420,48320354115310982765,3245141924431784232539526767,140937827952,140939335281,140939400818,140939728499,140939925108,140940449397,142011307639,142013142648,142014453369,42918232394773811676058716882441850,143087670907,143086884476,143085049469,143087015551,144158791296,144158725761,147384473219,147385390724,147384997509,147386046086,147385915015,147387553417,148458739338,148459787915,148459918989,5578376004366511059224031076404562474964051698578645202465936026715252549420090329815524323173848933905517552205379507854,149531956879,150607009424,150605698705,150606222994,5659071313056726952650778550529656596036855004604558437241894131607147787608116617147700740463853241137889526329527867028,2652161537661145679858215470647931183178565137312967316006318568848125605366229082782080495326123278833301,27313001375493985943,36573532514838189720,42269848960903835281478738002482841,43243404621879115461828206064211610,43162037289307330768059620097660571,44542112777886345611356556604085916,45515668438861625791706024665814685,44461220852975272587126889360791198,43812342201985809133755960339601055,44461379309302662587322272380753568,44867027501375695995801217406473891,156864157657488472107364418473562871460,164843419934070030979772996301038032549,44218069680258061298283212308616870,1654001337200129182779971239,25979773156997535400,29294747940331787945,30628055324202374826,31961283542161888939,34591785949463451308,4095599707183794017513014366204584167354169648685441430827715963298532876732729187201031590248977289340257778288075839150,4378033287599824871062517624179499050521208718359378966745846535296566397994249210971710508926394744494083992762995283631,4378033287599549644500888758866279612827813209872138773224932464712159003621879818577165849258974580447926306827126544048,26936753373896771997326899487872689,30830976061325863755319075576125106,3644646608061341711345616721587,29857420399139886651724736125900468,5070913132336882697309109884598,3763492480381300689683561191095,3644650234838872628229737813688,4417277155518394959670354581177,2674044787859293618926168250042,4516285764802221305012859180732,4516285765982939033117443495613,4516285765982939033116906624702,29856974740725743914825768683083455,3248480404358026903089242707648,3248480404358026903088705836737,216680227991626146631373964474400741058,3446574989898129970780940670659,3347527697054273456135469602500,5031297842006212819711761979077,3565412399737351657696087250630,4516285765982812925730270484167,4516266421989107470946063881929,3288099321908733349558586054347,4555904683533645479585176229581,215350837716757361802056450171237144270,4971874301383395579727426819792,3406956072347351475513652418257,3644650234838908665829293299411,4555904683533591429792578016981,4555904683533645479586786842326,3248461060364195340917863093976,3248480403177309174984658392793,3248480404357900795702069696218,4476666848432160529054062221019,41216362206317068411627154429089500,28559851265248772635984480359683805,3644649025913053013600563107550,26936159182022499016046890506032863,29856974723800339592255804840253152,29856974723799454148540266781775585,305742966938750860027394045238614333154,28559851261624356414445016544876259,171958756189585132967994804601304504579189477158089368534657054163894091856497148371538999067634538343649375894867378330098833126,233962301564954213651403246153889748712,29856964820279139505146324918507243,1341088527779806512478786399002533896846022052727232242,5457333041331187219085823743057387293824228495848625755573910867637216321068112182320420241662548744810422165631007823604,24578585761104578667632721062213778485020638915136288943643517011046193359376745637893273657959387577429279369048513658264357519212254968,5527941436435126125838875657324063964822023280948962276415602488119620729134246679726802468681918452317807716189201340154,25513157721147634890832986995585722050992880147189117816739584,36347989616469660892570702428739329,49477433819477179411165545513860360103719443373741935590253605461943392004,157130338340923956260304210153492876997173915686662,29856974723800339718400574065514248,30830530399283615249872336041449228,37321812696675042628810070742701838,3479275619725248328983523385117586881175983888,244591987919657472651178308204752181009,1341088528850242282008256309796248373500797840786724632,297767842154862020560867822343540447001,163707363415856723432928767806787417432286672885532,5527941436736179934889071068780775294785829829926345661427638102744449240108427840827346080283245807085173370384193525533,5527941436736179970725808197294675321036049972653020384900510301975150327186921670832604506719161712344875211430119446303,1916619174420104949667318487802589740013344,2341280274929994897358997897899396608464673,3644650234838800511252675729188,40891804032532165086670311747458853,171958756179494521685638494019384259757953500511450759134763815752323584077993411187876296765193232576826349176911200839696226090,233962301564954213651349218352329398059,1408686130705081409273813512685842487268861414796610008420816103241346688824407340115833039446296204226510156959334175892134542022445,26936159168723281982628836965652272,233962301564917944105729211220783798066,28559851377683448706725066174371635,10544838505996790878585371873455051089480949450164382471988,281815159004980933183323050757386934069,26936109651121710621469840138180407,8141604095638547892120304075643675190909192072249525737277,2068999877609126981555367684919829447743294,26854563988681688700292493863917375,28559851265248772599960081387231042,334986226631124635565961729976810870595,22068687921332918247471179847046980,174443973988401363246565036099699655027577094983116954663274223430,4516285765982921018718397142856,334986226631124635566015755579347965769,3288099320875715681430851163978,43486476661956663344217073532376907,41216391921715633288841700593538893,34238985495089327422093531833014094,281815159004971260741442338887001478992,3027308800529794202848917383511422527739729,10986215180696546966474573533091207212052285381694469871443,233962301564951795799709984695933474644,233962301564951795799655930503409702741,2308629786381926529147720057935600102414166,281815159004974888111430989679873496919,233962301564954213651331188558778079064,36997581374121130480728698708563801,372203474559489802933572223882201470815,40891843652660117640549271938537313,37322139518890485843187749662103395,751327671079381300143742187551609514912241527158019940,281815159173344405303593612030386640741,1408686132275240642550190035085538996402956880857937025702980847300946850518347896001012402484244026829232539668074463545754071963496,36997412994932236667391094057834346,30830500677841897104213318567368555,383601937152499370765384421409387841644827254040018607056572228646055319213937,253903155390880392306648525745857992563,5031294214637899650934769096565,200728924837970407901520284693912000374,37484250253795169763518807280129912,7171852665026073365665195712529478176565888393052274446602071262173051,353595011675925481313622101479824365436,334986226591506925169971285479365810045,41216391921714895419063365491627902,4516285765835455165716335204224,11539956792213503737686902719613128802120053547940695276169071976365261906081884503768550581076070444670782661609124855538684945703737217,297767842154860811782766282090261518211,281815159094106570349592524505558030212,337644682622688423272516633379289798533,3248480403915305045320213469063,348928272010818129802198241841128773513,30830520495764334128664042811561866,334985658654310537019091836544430643083,2703965711783543760327469995918,676028851320972059632648600993898366019000249702842844858751621945302896453306791332036334405381711303916899973306256,233962301535226727747097546739365713809,446096283949101959950210964,271182714529760371142984030935738750870,26611551472501694385977413647636376,37484091780545179634014868556158873,52093929536524157818781,201340051876876895224439377593986216422752086839429854378739887489584212871598031236109547229870673830488736860134908160563206030153746585502,2814898825899734948486219871193763530479519,26449272401930184010181749831210912,236968727547448260767086522290024252662352056466834517009813837733,2505891692298831159309897930663,28559851264039846780347651235780521,233962301555014424824607943530302183340,289791500574969112473386972039515609005,289791500574969112473386983034631886766,446104400660633770826766255,2814900155290158316873581431276759979202480,343615741612568149783125404800753407921,289791500535351403996074101564446775219,22068687926168621525962682699880373,337644682622696886934710375181049501622,285803329829580036330057194135986018232,297762730957922875883280852911151650746,334986226591504509679803576414528870331,334986226631124635565997741180838483902,24942005123252382112912308668402947864718257638697998562725724324169310900565635286301418014070909601278471892535247978407618673815689154,5659071313056726952652692428370122596506236760913408842513806129866954416538177900650861284887559512891352100941378721732,297767599320549959117363138262976174022,200727545634048443732645679314963470280,29856964834787577434037588602558409,3644650234838908665820970751947,353584951521513355536728045205090015181,1673766365615657237645145402479577741666683686613247614016661988752700603980177509445288601694893651298527922747535810912615255707854136133392339,281815159173355285635898075109173499861,281815159094115033863545688613008447447,171958756179494524541466274673459056842856206467625159463704463608812533420579757341028030476045694278748099175874846950925899736,1644360053834293268931615558167771929417690,354244615769565360657607717522465986524,2308629782974481707271758689410057663420381,1408686130622419137655815560287573272901291196855836158913983997026869595002204735373122415310382290342176031506441814596967140005856,29856964832369726425382651124258786,10544838494668413763817148472316243839324755123876230600677,37322139546697403061859105378801639,11539967888985233105461121306527951011982709565341859094887996531134851860476406198799501966812737255115863161188769441082171692568123368,281816538684202956582425836142583879657,281816538377193826839723596556755277803,679722789401884042059600756148222616052943646916894264162443523942575218758295015856806646512307821902562940273399789,289791500624483086086589599843102627823,353584951580955029456525739244800514033,252563705030939839788697532302248220658,353584951561122601090581810463697344500,289792230989307687936742755783931467765,269408099157033899893044085076450046244453651451058167,1776449556381202581195268967163081991148480721826313464077824650237887948015365225035795732477,334985658634516796935760820683008645119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4230000249217830400582514822425620466832787336842522306785845593454591136656268338072689625427634818035554578937766994712257555592081003206516903971935072482246668389041651036699840915881396227898841625313223669862514642462514030662340244413573898696884200247147113742745679229618861630601094108511616331758184232458151253994345639006952765011901697999066411179776696497655141380974286367371164708037324201995392736036098751060456186536496128207426023009385827826352661398723897291240532950075908664473310625872967205801517833771092136910505034898453374913019245859158895017494674138241805564385954529219196926101778566420511635288581649560375272910301111840714682536877218547106123691544208292818836978409297555066233069036016877737673925226334227075717649853359794796878806194413188890676604546207386245967744361749724154083235498628391997553268133682484949179861848143138766825861317328700749151491484497606967897315538413752366519150463542968398147763471081286232191116581546433483466344445077774500315595478071559356392835901432804602115392954082249371571068231166785214490878185449057439924784147120063991156918554686391771137327185210626095543370435651005325797666624229212794797058602996418436069284049735056057364695605166120628064206552635775072942797830586621208672785199291492865602396974312959833150789104137718726117523544060916598280564868925255699204162838968760319692355897923040468237191687852188730949564114489633233120044944501526584043031409425884861029967380205492960765084415587595842000102530934909586765025838381710649981771450829928454893792882752489117113922225756129145573344961830963795009340213623273254155818639880209778295615962690115787311234438222454981060830533333923409603917349038178563440334445600756863379844871264053040298294198418477597318851088665618846252133941129407518206271834460752482655845903880207522462319844957398922235461232210740739164814835322612484207391247127870469332479544886054724402134283923564466238876385077171542000805882409126888197620203007595981120169798380863097240218355084359603296545281558572793859339518861916378988773948427841209264908350031494714603520446440668494855969661874934027944339063586842730875367805091642878480093255286960403564186811872326166860361899078749276669151083329707555345564326397753308984327809209745664859564953666310984476248219539524896619071271160178101031902835246265664099662660653051453090479883408644921001122493862822686012372043511464427793873859512655392425382171980373164731441876445173470059542730553525723116855560852273071646650738084981438067928198483371053332024265008607698530341488470367111449168273222140982938002531988972060833932252893758375289561083298336845245275338119717111930918906378644215046297575167411893448380522198149655022753055014905288516347398512776296440798299575308209577412409247767016143526388845888179751405748634712143750954645126043331025162226482675508314383234694744862062989887816750166358186601253586080602036012811452138962181038423498649479450360193936770047319027982439331125096364133988820274855587932975350549018217394630656084044668016386374062236943353195770113607428398780746949880570482582020541716327914843595395686313412450223848055595084329698360024070621179213007943631096363956583895761630326042774144144130391069006200661681791644673025297187780629075425657037804128678785793145619381797871316114901518465801624396667496107854162116761567373278343209539812998097859634300617560420263521702985555333838507616328287362917389969499852988406831081979063837816144452616151620238167486035782231060030867117840644670236263210397194917269453614600097103860050919922106521492851913842440768599436448514345483831328362617050326652978896520006782953599440277363678967215073700724712319855795358046114322235011386895555621349260906690327603865650038853883680531506933285108820505788568361464952416125956526732959358968854543647494040500443566891012690481281366222626921475839745510572459559636010085481923338897931950917587493214523949398534807851281330620075281082349920653976397896103773230922476185378782030234725928836885191999717182352415419064782260843095032542261584821927011669246263921697667686261679012041172124989253413872404681121310768376272278966992904966474858670476295054417437100738802)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2308629783298970546741874668334593112020992,24503042582760059558288850816505857,200728924837970407902619165202551576578,33103031856012343559264981431851011,350936555684355638941192705867319154694,40891843652658051298895665718630409,297767842709465203527830141179799803915,41216391921714895004714603023603724,180789044280397931634582743388680099854,4555904683533627465186666747924,690804603644619989337253241031452221195905151929267387359232231971895042117618245311316684250963554669219385469671446,5527941436435126125838875657324067943407914559242099519473587662686341532783453058508541992393733597593783816456205604891,334986226631124637632033121417578682397,2308629782568744379888528384419723834824737,2308629782568744379888528690664498496018469,353583896776796470836774495817057769511,1408687486448392713068984534488268708231789971337211257952485430746027634894530528727952986012814000326333218515914485540779383167016,281816538684202956582497904731738085417,354245183993957793293813470082250151984,233962301564917944991317048532981880884,220660610242190476886619678899851106358,7908552191730848216076734428759713911761375464264592488664500360946544084515717097507658169235427070383855677,167502038204720104756529083238304880703,162184233775764140360870569237741705283,233962301555033768375591571344690518184,233962301555033768375573552548134525097,2308629783948037364619671061099467362277565,4516285765982921018702288820414,29856964820279139865504664390113471,29856964820280025435358374872520903,36348583901434320983144962203851010,244591987909753951450929009756027132163,180789044280474099126541025832138447108,297767842154862019085020181464122136838,297762730938119463065245336917692651783,297762730938118252958780025388350314761,29857420400348812579478538015906058,334986226591490000208712833665045633291,334986226591490000208748862462601468172,285803330275256584802972368088396667149,157130338172143902267518732275659071711016882805007,233962301564954213651331188547771996432,26449272401929003310474641363015953,568963797081644048095751556338873864688407805119420138253045211426931045075207254219369985150526796437780,233962301564951795799655915099240569109,233962301555033768375663628940072196374,289791906470754029510015972627910891799,297767842154864438560044946779058641177,61873882743089940253562598620828544181005100395953135930480923,36348613544294975482225925896018205,28559851261621995177147189905332511,26286993318060046896767398479763744,289791500822568000662839593871653607713,233962301564954213651349202946281675042,281815158975264327168581900466495166759,29856974723800044570442618959862056,289792230989302851790598324310127548713,27748455833809861944499745350949163,271180036964461581656322212317681588524,2308629783948027463517798767140080752793902,30830530399281401352353118770600240,1408686131861999970442133991251386388105707888836574630314222211034254524203029858830562979140335315615896128466238398981785587390769,33103002145452433817909320525551923,3248491284690277327364642052407,180786691055414826935007816193742739769,200727545178482882498184913062997465405,26936109651121710621469832621758784,4516285765982884989921915050306,22068687892318255800852101250423107,271182714549567408672370972777689913678,54455112777958980426063,21905774902143333542426947486849361,36672854840491326993900825301064020,3288105366537777359709937375574,3644649025912980896623501023575,36347989618887069755918813199604056,3644649027684030448490648082777,5159836853209985630387390552410,5427395123654208079483262867803,5556111869978225804651614345564,5437269626206829298261298420061,5397713584015876623325587446110,5159816296010221388152397011295,5278658539781617894542712936800,28559851265248772473837299709253986,40891843652658051298917663467379044,281815159094115033715935707226313070949,281815159173355285193176217340144261478,37322139526144040796913117822327143,29856974740725743968868964479965544,40891873363220764783220973956241769,29856974740725743986867969558223210,28559851264042208053658877703493995,20991059126106282218573826599290893934352875913486183671312356235969181494792242555180485153784089730049470726138182332684652,34400957528725801118401359754041709,29856964820279730161315023095765358,163707095806914341065451069378168037565557275629935,163707095676245912167810699408232620657322509998448,180786690887050145741343654714395564401,1341088528850547207576482719795803471126791082954987890,370973870077892906436802595395141939181174326491220686332178379061651289206164260706466482933003619426144246184683978564623767923,3061200655156341463227179279109068066427204386973320297097224758524805243836956212536380458557678939033694436392768133364689966045556,3000315644666086263138759895289767881472241886253505744156396393626434517599779473208226505467026413951199836032983490136572361283957,1287211731689061386545984753071077159515751818330380662,993848156205877428237179536917616913653569662451259767,1341090720299871455868478204582732670669390417730378104,171958756381254961248802494517277709521845322370353634500282546833080393571057950564241179178730358583206907464672399397511862649,20991059103942202702815707357599982524762720516066619501922357017067299668943662486674031524866580072274491743318236001835386,379773847114231470365514341684615737652417933035902905628492211605717590264486595562184435320511057121943387595895003115692333436,593311275391,8018640125298371648634053831734214084919610583744669982603904625237116382567964368295019059784713103338477952,7798464258163324783519415025785213738603140344784514994725096096655971786463469826720297278686141037429234049,330041766593454182076881282,27422946905149825990960749471701379,26773830569670458164952863059581316,2562385144524194623315634152160240577371963358493364862993335454289339161124372293063135514009525451767697546280683280774,371664838839357824815993140167041802741774788274008087451266902143192044305932398201589637587445104421150001113440728019422517639,3114399134420688803989714058994491590768832532048722893192,875470296023690596394677211002133566475328172980013970532478327177,3288206919405948228712668895639,42269383506331905562609613042522520,1053717844979177208324426795761812552790788022872185241,128627666623434717813040380341575231875032212707738,219331625674938510949800492043285404059,201347774554968708445247250942707438794520569396798683822887553338675858724368084201676574640168177544868835862182531067041691398881503451550,24578585761104578667632721062342216649721749193945151833848578288412580410689463280913355137935301137058437887818154516242144707926399391,9762162701433476832099597008169797280623143551792871389110813336846083231903082091649596892388854422090914269,2556574770826353158783907897595026832802278558126878023732212037151706761034846907246127165795948606753283104322551215053623737293282,109056338463503529847087916339059228348263622798950435635850130782946406347992633455296983750147795394600730872623641655151672628964387521944968593775103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2603240185566571722586665300978909639255362205829983517881923402752756495430407887670602687817277803082916077274565193724985100514879712132480271037652997167141344952846910899696162883476952626496670833996253099528325881767055428819160730296714124268666443807920394685890201053749350625724565530953279332121073047164438954641359024634918696386799259612285531956822037402060211441350400343965029852800639869551539048840062971791630295154073423921876087998732187149823226670590289210934341876483266777850935400074642687914031347560787669021914261431288049913948671078863720840994614857051592061311825563723100395536035562565523742323958976275751422252631246513988718184494966129122539303573663237419723134468254786783205430371905527935343554211632649479168100797929627477193101539627353582921565693131815468923432269631466410066516934411416206949131102160008378812257035927374752051312878572892160938039542463586009315384737041242433424216812985283210942375548891740688089448406574859991550368957272602500410455721908677303976688033211197278054429968566513061057998367887472899291686246683218881111806739176307398401415193734570534113777750124987638869517124591134059896086375659818374804235142721223578276232704549024453675624993671549261364431944554519321703710831268363686943337621597313554792354402301872699419907059080968268445728793699422022580645630302275731505108206460111549010541330003935125738133621925280207467854579647394581970554456647069664826125806117843555525167739222433399298168844637631542448034960314028943823033882846290593175300351660699920303076358238231585986757685955287780135234107037618973685627867174870931052339957248400144992426177301196613203634790169832487737000203247939193966769267549732820246050708597378032615279515007592596950982363266348150210272285141390617215398201438780541741528633370455753133265571523842561065729408916558327948443806917167600520788176574518757691767648233251849462814558949417664381442429088582575561609592913350989624604021402777092246471055958554472344307990976385094685025049744405575041595943316158624716976911417867006747391099112020810208005009285873103537082955265421298762421329033205825763559913635460705609418548592067306236681493667522809437138489480125526161540936464108387948993295513339844827018958359210866937449493330794304224298769920689001348006850578809826466727836140932406881115228912068582040675662101768922590299973978654963710748637616862041479937016992570624801447477879953188379330835546264372095554252370382435289554586538838777542045666447398317580771385812428212130843048627758627500842239514576820078018777359290024064619839084376276161132779422363363631552706517532619757845941721750208908779071231965182403743447307561716399178932170989002840754623030478209630511139318919542404768779146812090611291736009669978071334921140295661141022441734564194078973396830359816756314957375294998847959430363811622858720582531701226137671697682588780452042791094930045479162650463335898955685869410967891194226205542723904382812222253805646643395940333577280926086208893455281824682667762418155995632720405083469297740332158034202778240503620142077274131316746982769235520273641554199203898248134193202635767782357723500474815944818925645708767509295755472529053233203292345021416491740446267036721913043130890389439511401922621031491592109138831890830093106859288257560908460534187882697742446)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38182550829008197860110573262464126790769973000150555219055154532349738823742782307679713995421344372294559046248,49477433819477179411153569969444070685207682380222658367190544750686247529,281815159450642974103518793608595774058,3111301646271897300555274020259820404499026178098796752241687805806248959227613529263724577632589350314392326348446150054045653506667,180786691213866316260023812696817539693,22554891214652225171886366141913710,38182514079275647620473031611347965123719720410635113981473660815570165503631655241382401508922145750345666632316,334986226631124635565961692585094027910,38182514079275647620456733333030145882802098063775737518162340385862214773849682855951375888517745807444513233543,38182514079275647486998288287300044446212653744828011944020606190827961806340058199741828795867259464518239099528,38182514079275647887544752353781549478789372212727836269743020579622148209598236322760255248845646825172538333833,38182550829008197860110576246403545249489825932444044099980195135086643607829086950463575354378326447494812244618,38182514079275647887520297974386609738749873968552875348496959564454734954868531160917885074131076829274527865483,38182550829008197860110563314785200883765696104236506835741711137906316804020710831229596396303934416870749346444,4660955911744498538043598218303385441714401112086681484615936378863421934881879354587855902633644642705447565,38182514079275647486973841866291084974030863775038106818804628168279367381941554752493668647632111373910536198798,4640293040842751298145200755296011166447101613147359036318012706930552544506395097173162165351600941272602883911665687183,38182514079275647820746263644588717640008079644585026144334868009967258705260744302891614735411339430672816249488,38182514097194426144064478139840995760001873772066456514084940052944328829061108615818518141042111164830969862801,4660951425692827997175658562503802018360468529905193134233285506343165342660840258884673488075659731347282578,4660951425692827997175658562518625216028131263006842083530983501227219763099326839286593575224186786015189651,38013280590585171449986091358930702486378224888156634651327440449547028753536892190329081651991387569939303923925724149422740,38013280590585171449986091359130975715427526222214203157629096872828964920128552378746624436410112921806836135530851045841557,4660951428427058415685416122006646029656736285413315173188450233543878065879741468201334695168757169440004758,38182514083755957690973205460840909784836133822782182111819384620083498204184419060561438534202704089526873201304,38182514083755957691022094324272937450906576519304007187684619861531480674199686431345943685397024170475274738329,38013280593050051438140207275952801363852033353675392730418942540957952967745073229141698006160334064921907893224546706234010,38013280593050051438140207275952801363852033353666346252470067773872038122728911705707528242739456705559060393788733690845851,308697109349924874073584979984235306578191647844979965746550686720990929991559668372030513415150478217171963169488997936955234972,625545030918591371707829501930849775973841539718248699341755115986563213126419900258089266984511012112641314166774429,37682752606189445923608942236943441860618977611678510223395148527802318475899049992876480323793865751710697036612575047031454,312791456391284432074672792553290893654958492403811323708375782476216657339436302569160371942910556714145203959732895,38013280593050051438140208916390869395542692646876051812034352701287043910258963016270490683889598357666599971464090658904736,38013280590585171449986091359097576473559545988343745722121936708500365044346005687981194277602498486015916466896268062464673,38178544582783034213174665783571628430929922625294221967497457439076533596988207727318725511844247843540518646681357676288674,20991059126106282218558147291802774664878228926120269221103657049553769669326433047029109506258314143334406029604707658472099,370973870077892906436802595395141538646933967715985338429063494016342261378985703156077216138761597021523930183853378981100362404,37682752606189445923608942509949248218632923408051295167765760649141957007711389403358604292071058924250374215801910339934885,308697109349903941006204457044785451274792311416532673740711493768882207210189570609974423625977369403159132582634245256281954982,337644682622688423272246417401647569575,281815159004974887521045105129060309673,180786691213895330036846605238414875307,1481004571746467187767210688394810408147628,371650791369730738567003013726135652810641793428915108085685462133783511077474887119697393274562288800656969214802229513135692461,26936278024267008336379222115621589,308697109349903941006204454803673443737814142227799981161263228511856622508081451661472483824507295315999954253735316089947134693,233962301564954213651421284744609405670,37682752606189445923608942236743168627589876188629567673690615947008748003841133042937317458402963249908117444447653008087784,21905774902142890748511584419683049,26611551483382469574447648922147563,334986226591489999765774803113902611180,1921986594551649649267268345641602916653847,308697109349903941006204457043144779575020476294695698951317803966123982678511747091218301827612623381226449375477029941123586874,1053716383477539874763052580695270873411886997142510398,126048801236874839348544648939851146601923570882193174271879445225221207733574157359632846907330632696,308697109349903941006204457043144779575020476294695698951317803962832973563869335006908363462497922371260977644209870214426369017,33103358707245695955364507380620282,42269215117469833962630544577698811,171958921685580037554098322941530360208212175999867650199808484451523207407768158503478735208586000690243338456806152724921031676,366309541181893057318067199]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 182242477324944130289859061473941534783514993874165419118976336108109981147811398280319295140849798695193334335909246475981702136083314639864929138680180732378470603495823008110338554713452713732437551010339744920038775195164935572335190316066284305712324697098231313689219693038733527748991901844764506551690648122056395314863073606029712827712721061635329533642886318353639000951069979350906088825972243483821575683498006284871688907399348747909810689770331254423498420000023656178353595233656905792845585576484783094327346896651311654457811426090495395747675127930287234781908847732930945810258117372218978425168945244963218770439448300324943519396995255545911088086460521997753560334250689010422928075278929194726448284655007894365936874459644531447699245344994141113336380360513392164795950844348089982350745665284106468869380993095080912236389696568927076051236804040331933789872858086192089267616667978933617187637942108346944237099177932869611233591873578659697093679604665469672300267258032936068740619153396094663366603424539794289564186701098917578603244629679877750270378585241434250615585317734007210023151797043723055469145850274427736995665382877763940956121443248671906468674380271125446974940058644336795365975296943967936747572859721323742869929011011220988664352169283319050859413506060622281918482521983976261896120401148746545816402943234637464427598401013838065661899627142633967466790310013429761602443465026478489553522617807079651499874496272294383706724542595405922524073698699186661847226692844433444700394539561171613304821852030458446573606943527724165634252840453424502567606076615446049020185676936289124497411932523129950729219340592988677434850425146831169184332373732197232332453217692591542045853300597007648444618299799654149389497247146907987494953315730952517578384835725963701753637944018638257922942441081154320458634098795356299867091588725794845823469493021987048885675134079454321845818529748498756690560674069598202650680093493918599263598792916651409010428636257760412492863245204188929037429505973389505438370893497872285814554959301593473301478316717469639747300718640207212345856791376690389622645758330815512862371386318268046935899537082953614128583349428962117104439893364824255452782209947408345060144067008385820408335865195040458337228474582091477870500343340800368671572200120850285106216073293157647757511392649073754958709636420131238410850272873467269236322351470672027343421086261670281204878223972400049904855287409590596540833180504639841780039691565547800653578800955260439669555078252273396998347178488972361922152713111895830553005750017821742180457225290170727343590681955292982986095492955069466253001473294618846885876340833006672867525221503892614386190840564353527324081951952861880839360523586781079005223912740469684553471269913892186020403948343995230125678972089348181824991552763496890007643638940308662051892204740733503627100143084648979549720294572851194731403713559842674838194004418225271960900238579750120971359084313518581577498772449300314917843266581584372)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [312791155337426107220993103099204760911516657348036700421675646576348694883575573018171176353275411214371773135035392,2562385145877010250961147046367696244955617710464542460134721268695757448989805380702051707758691202809232486881046928385,2562385145877010250961147246640925294256951768033048761791144550631924040649993798244836126484043070341444092007943347202,2562387610756998405077064068466573718764083229222621551636812679619971657170844193318405876705186185413201785703603739651,2562387610756998405077064068466573718764083220176143602762045593705126641009320759148642455827826822565702349890588351492,2562387610756998405078704506534605409423376429881703167046973008710914171060631322111083605969478930105280025247556410373,2562385145877010250961147213241683426276717897575613254630980222032048258103303032814677318869607279421775457424959970310,16458891953818143569227199245614054489710500879,312791155337426107220993066421117295318265880422198308042507960760618874206404921340475254397987987740812502380944405,312791155337426105306648007311502513495126855502200379568503054378941780326620409671109575611339208246869547521514520,2562385144524194668115997990407471475531020851190644269599729297843610327277525080187853246969332924774329180393845136409,289791906470760073696248072816679328806,2562385145877010250957592563678907070427519694511319521327353087465420025210459285285511310339575844600412268771531660327,35864848692017765343744144377278456221869741820800032495581974817149471932368889536280252489530753173177631463119596919299112,40288013329350044785705,621851092800929650716565915994671238288271871347687870966763568578781167677338279069287101596768858685853655481031728,2308629783948037376709519607059730924837938,5659071313056818699322854837225416893292466424740668021960809754254984537634835505772589615187023696480824665440281271357,41979636580850329333320710053925866604158836153669117067022632811273452171831252881022595409174472233771520324059280158334016,20446649804586983493365858041240643,44715231907040337173778,190364379786527528689797573576860951731489330011412,34239153854934670233810918113910039,5487593782090018179124408294862457755860026677632444730712993272683725735476182643681074788501551589098674331929635036440,334986226591490000060922708293792308505,2341280274930123644332304671070783234546975,18824324433768419273541641257098528,2308629783948037367038113050142697527188769,42269215117471162128203851665415458,446104105512724192085253411,3000315644666086284071075687140013449897477011374034580030408219782873321455355959985388556261550540705136983041538507636684141731110,103857689066296004630471642159455290829407697806589199626083623,40891843652658051316932061976861992,674797538664084464708138558194312789238327673161857181765033926420721675300995284699616504976841330339799998503427370,297762730938118252958780045181438664063,37682752606189445923608942510149509225466366735192346063393284970650369544286645441189460702296583167094242213806936787361158,157130338308266154443240226799142852143397593161098,4516285765982921018684301680011,289791500822561956476607513468725763469,36347989618888102971760691930766734,22068687843956943137421666868927888,4599945386497735098096794639884092704081652233337891954868806931199955635215048619974272304063348467910446938553011248529,49477514649953249346987930265661995936833724340658021453655996312406203797,568963797081644042623981758118139894819376674840969595629074355945843322628845268964212866097304148483482,29938094473203659080596152629403038,114098478496,2248360270018290800717692247466,35121160727127232602670270691555920691979078911567587817575308856507803952921491636232190374513834080872744215304511061859757,348932653486757012514218377358037032367,3111301632224427679626039693724716019842439130776794991767535632053883605921040938119546105980116358483942504679369927008243043900848,122688937393,12359349148265862711576879661726096599133574075008847093172,24942005123252382112907382966286218916898569845769809872070108393602505034766721167015792695818278063215412393683056249025185588797611446,304683694895105715256171959,112496207391879945482244676823769701351642450470757402611752376,281815159173340778526134768148231232953,1862167348761152627092208094084527529500090,4599945386497735098096794706633687576610092308182320272667310512534471958860447680819322548507714898555464126770576465339,312758637222158616274326828501480715860518689014113538829471315574703581037161141081148184194642712691318452798315518425059925436,25487849515255170451053147053336980186047328901914384004730608941697730553590812071111562226107263902531846363441247267157664757046156734,35121160727127232602670268504071515275979459878642832379729021106918585885836872481399320516571503795674920895225287046962624,157799504947773693062336931881350189332640214343098561167046509493542849922531495194493655469861994885722628984406971768281015411557466742214,26773880087272767449926807406616009,2416733410593332912086616513994,2297891170954313393351990287819,3644649027684030463883810872780,3288099322646693184499247095245,29856974723800044570442618154556878,4599945386497735098096794706609239165093989483773055521528594958410227665837539955009050540433329652045289946637884562895,45367528243376085959823635098722702698876047051645612751503648433856802355898415746586600700844997996307514749087531342601680,380175675588462988768275641928414807704264011692482002,3000315644666086263138759895305446368374236962151507792217843256324673221707555215147762827571442057685523820139665414486361951542739,3000315644666086284071075687140013449897472937799405147468022325046878750845854697149057375186396985864702251172098477975805150469588,4415972265571236923769334239126186433024466390,45367528243376085886424951950623662978403389678253773622099083769193002087079488753376912729990906006940515580463582506229207,312791155337426107220959703855843596770712805557852456689673660725442502328586161358416601942321551683995328296623577,426761587546799704031469019,21294430418506025786934206514259845263562551551954648928951772,26936109643867417779956117622103518,18824324424095979590810715439767009,37765384602288226998477927822124591673574775937033342499259554829919973514365262886524864321844070830936451007365760529047014,36541956938209240966662420811063165305217582472679,1069699889406013868998261841386,128626952999588363535025632936630347485101756390892,26936278010966315509361283783073261,8386791446458905734865920932373270029564791327996053134830,4745496987223230417133649021266538436152844566852170083282773814124016,37682752606189445923608941689963862229273159315541433108444173860507057538699846636025088381036935633279459147163467534933489,253903155390880392306702568941386440178,710665791682042343941083456353996704849179188379239010204604297487674836185718219890144114246764937050271669240805493288718644532301743086375670757495774718,233962301564917945434038908513114136063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 103136456997850174806856363060855381653382646416586946931215876574158276005354863150613364096053140506667114153619432586320962338170791023415619851381212372187581862087698337660166827148228086907865653064097309167926313895481084416370830236711163140897889770768712540856068619035461077716566701359596990138060441831653307285697041005929745568047801056001177478092111384280053351811257226444424615336452135313562915078997889503245857290699843010988468287099128003987111976653901287510211167215260071785948170502249540683100336597943734224300960110925224912613623325555357734216427421681522709792726125769149503192108912397310889025596469994450741665018239597567135678859890142591383585696414828953254686480044977911710757931213800862413896333420915632824600718391718786564154877249137651537640928531783103402720322567005234746128466283584503418844227416711709170727420446544032692823446892060025340979882701866513865798940752580975416259974329164534281810079126561306608166429421858799845936024558433460286715999756509829529656392515010683414364427579547626663126046493180923627415930385129753866074824070344196988633967215692398455937701010736931773032971962901538041249432944129126453421601351190695519654979284674463506096688724824417509103934468684272172688363883789633270236221592965361875552014846272355845863609835679698211464574718121714730266055823404120797821628511119490316773239907948828310622144715788942434602436472181739570281170072782765711213390075286189629739401122504725633796808438983676355179352636894695145822856293909665435832730660938626798020110282031797671599451468849118910540889026684874732305107459128488682615425686305535475792742373330176927700751544813175739143365235525828169332349843811573554707331333860610010237843827271135288242390117933526605306031643981096651857650708737967912426003199248311768308559140343163391416553117821417519767480165299699816455559373777718416462958961927645380761978434383623162829748019655101114155081902594793739902270625311171811547559172445780000386050055494041323860044836870627323920735374244973438571433576202996813110353235943825294692065913239531260284766546974926024642395637936173700064998708520090370156609029486384720175395288132858183967983520544209265565159354258995703303284403986178621697496770293877607617939870310120276699490062627484264231470565225230693163041836827675729105558020452619364210006151782760968583458849415916420707567317245927238256404458227709923925228788667776104807003552542165833553210698844997749965618619566367532170685526933548196154786461205559725389412206373563373819453405833885179693772653784528337556240638724597702873382172901081799575963867313344340360800553291787414103723309753958419597177755513972745864798510526530595113998789869591369655107989592538110360216516609536748764598617562277739967187890956861267268397948144118259066739876180976939844103019876578929038331189723762745830660959484346559025821908408478670386306619365561906153047564613998428380657979509334288617665043473669281308476631485559137727399484227719483460797603121290734161152800619643346109740195895712106458706843489430561859507940835048807827725237600266781699138404751596819451592754092374293794696569714988866987937056224179779651744600937908749162539582)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [289791500624491549748170768529975025153,4040897443360881755720910544387,311059148824475478297567515156626939396,312791456391235156869959017682370166202246703946219042836187209179124481324112169717326770910795031612830405745548809,233962301535226727747097546726480322058,233962301555014424824607952337401552395,824322313232179982837407617887274221880606901335722934850006033346742557948879346952871002481645085368029,447606166437992490392351740450328299844841674001001433064397709086,36663600013810268202193022739620569511224959097976106096450075137488822049,4660951425692827997176156128677580283395839555263504144728148198781527913075495250107001188143558902451117858,546329209269126762632302446688593689638892361587204096438724304678,297767842709465203823068113952579788586,233962301564954213651403263748224851755,45367528243378641174153693029274646453765353850331397494116860685876131888475442790005925394831486500817757377436430087855916,2308641084819890700932639740295612485345069,3044563282900834210340888706837288184381178798678580033861893461374304165695952315728828491708304314789073911816467704895082420346671,25513157709174282682218376104739414928141933905928956340707125,45284896247276553222876554342476702123580853699708275376036461228322729862759827805922592601421274879653542942094661527904055,3763492480381030438511077400380,3248480404210452950499029425982,281815158975264327168581900465689861951,171958756330810543266843704762564631674587367214708814838007627572934037948339428819990353722915217292780191228916361515438808896,180786690857339584946068513693184008001,94535371519139991663450089692252853009967264843701036034607146274020004872149536948266042153714749819338298286640368419787347629323013169075,51971370110707400243310895384605878861772265918346306595857281427638681056684264377849674065444222050907816210950093273968383973105808235013222418194385,134471621324560886053047330692977217708696526036947,50624384756831494724874066676921438751685946805982794200162274,21371373725824522494926580266962631133649178872356023410763487682337571782849751785445,414713754945109768062774284027283590021045733196087137971846520821,209003787953555723733045321710035197596574578647606464326517497847,20991069220407744657409109721521921277894859977268073653471983237383299642983171716849657104687710584204031764566635756756985,1712159030915528488829876597657253766374255208376367045685400507097082,204721557802541105803212921253848031227,6645280840870082552830561958832198327430190067475116531710,233962301555033768375573552548136001535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 116224250906567388843616559007251497538233808032084338365320297595452195718170071231249675877588568943047631036027248490926291525514019911899775180020445697865390140872084141345061798993461828154208191021486501166869877783736034502421181379269890456729599189118589648865722953917533350946530201053435532993347402404120598633860774629460287549021068637342602191757363522897611015800325050277593820721444239374929999454440946685941073642803395212497618767449536553679566554220987515666966688445850446201664592832896496417029565774858794253787974432633470671841955751634703583575651647256790604354461143467155300370733617393813997554570311140849448942636888250585408986701656167003955127270981782479915053818941285083664378595140206457715939780784519739386235627733534756766881880390779534566637757730848809739729066936439987583824289747301762291662597637060209635715974599305284341615102270738201525762328947282586502542978445151540170836896471364955611697570592888396739253080771452130110904572724262560417682885605577269116616743750531585385523520689065760809596715243810674683546886320885116294963068733068169324498614824229381017988371665939815896358802913128486759053071672369171303275465349167258614097535142851391258924588622479699113476341963263834145803142086042427194515202116554927198716737450013751521176739884049025558869961645462912146927209482044761129272853937958491911589870036434001866027464340688921712347196200823891644996801477105248314105119340461021467349739238614140804818555362486215553576386415817831694648181803804069697401913813432081139100531520811410645291437200666267829070302908920954830838601725847885896806725246692818362903585563028336021841420810019000636974463389001338025392388287665081278200454148885346608113736051554785360823539989996769293335387477306296349283591049206296538249792443462625053359395047322933868370632730615723324278893652496227403336447574033273609562675334130970495365254510090885234455259257851296820996300644253332155278190448123331981816245862400694734615007213238003299466896194388683718542160509488555196503145431474857165896956614400293139973908409771991209486165587769780243081329310125377300320708965898651764118098424113104776322456615019896530647317237139919627734696657474560657823020076443797995748868305272188700477714676102892596897892014105810583388098925150630748639983035238157728778542169816674062168927504928020052948703971329620818924721560446034843569029071900293820412418983119346519981739624855631115927125930512476867414368528919253444084654134056561436276973054420682613573472273559892226599941258502451036392954313414107997010213081221954177936257517797379261113757571947750755613634325276316902124199194620849180359114651027758270012611558389439897084752867901916921096841153188265139198038908063724991451878159661131152026270377757584904468581513444809844324273065524817719963282426961881522372987837444524657)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [568963797081644042623981758118139894819376674840969595629074355864175554567820037733002960313679777734656,244591987919674398055266631612733235202,16414992837470811285772379234982570520812625923,297767842709465203527704007399515889668,40891804034950016671849786357063686,1687921509980034690389809731712177905803271,121319354978374359577964099074269142554329829449738,233962301555033768375591555938642796555,26611640619901001400292555427684365,8386791446459307148279494483589817672493698998503160782862,29856964820278106541585164924264463,180786691055414826935007816193742938134,281816538654496022417107622021683224599,20446451664061376026633970674966552,46825518616197769787405677231235006635960620501555098592421988085984075805,38182532481020910477718672211811984870715288727011504991974661531985529769502051980736079412081226678255491326010,49476678940962665247673913446157247512644423593440694731513696645272739899,22068687892321207279888501615796352,312791306084509859343764573936317576688815334225803384068272853797355128173847831847501235052493528355194238492844334,312791306084509859343764573936317576688815334225803384068272853797355128173847831848556108524815196284735143511433560,420195854664158456162137633969633269496779892817794820458344291183888202199104312106135135274694681396998491928901186289825216968263921969666339059108268375833799926109,11539962343646175361550128257690175094712359394553310220699358455079863560734362040699167775029005993308515827500419195016888044996370930,2562386379444304767744119423077414274956464394871107343580804528775544285482765843234050834057279292658531357446434300411,702387812829234337906395799149375701224185837613916667993622452927005394087157355859963672774755202930562899004736872945850651283790620937611700149470785098462610785171112056285887729594233103641265089651199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13716772799338270721744384673708078441430361864097741417896479823803918861598889487154402653379519059917470033758822562103178580507954265949225286604468216768065157727072655868306353295640417819987527348729029208661952190284815870620394482738238974347224935642255430613126918402685844898276272031026492333982644396760145703373910827395953530481674152366913701946760111717829457728248565965852636746223382847130322495871675500867580492089838503482063947811771905389336776461911460403647589586876039756468384561522813158873735182804011666882890377390053588454698045441454361191248192984806534124833026468407616106775861496454611498117287016579472938612705843625266175328932804512461227562935174951026010556213540117582304228581371426746414077740956119405062903847896496561742272347657787465455463940925635796708070754060959875009666648310565528142911864891116961100957651421741865576713161276334622439387484125758337786125247878149743662834246083500734404075856184827038218283475263818601545802926237299005327463372967382365960196342495260627982889374044880434029417499959095956491985554998781896047448886701339765191956006735264329528216602825690576150438601678940875741868748436976150016143950276424077406381859895764416597027300211333492744064193406451159450554099435443338847707516786208384005134964046174140667053438409204062161230246155354625455524855334563583378046331543742168691351562663620463502053177048288513036146543208954326222847542108244761664270190337106552768841347429789228231306968016691041175385586691470308666063186976815743139451154493963909705185619593136769474784475643363244586973957076829375054877379773352669504775180228220989334149560135045378946658170681304567706081587814487224828098828281331448433482477240554033392845460353228279204410832524740059387007478748150621366503369915728874591185426637687023302780255340393517366477445706362087492597241475138887912240376015567949965299080437274814929351762383303589462745091171252554283891568513048289869985159531971691349139117650823475934669603903298872447419075910543462915545829413900138622328446413288086577713001606586147785715888354924783395204641573273288115609650654081207312059382270883112895956719173155357594017032350254756062317507204720968149880684455331480224345189083019537381719246703996543176571595724657397876594531253555995715193851820869649974290389223012595310989906543787367987786227600302801736665087602398137838436911001050751870145247207115438583455521114463412553556952395795037393512931140635491301758060767798648077384188191043470943327882684589274620852803243639884801426878431229774082439198293478347125107007397304666548582937564925932525466670558896479433256822200172570782932989587438065437394701802568433041410395943326505253604527102734849950845247029765394033611972823672635261987303616186024454073815010583784224362)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856964820278696837386727805329993,568964071288992016604906118912035847986435936446996309602081356711212955249668732249304533646769232388894,69453588510942876296872773207780748879318441753048046341439740706076117382089380349756308663797130015,343615579333458902830439810956124037920,26936159168723281982628836965491489,30830530399281401442425111318012706,90988825629423440748023746096770632027795907945253,334986226631124635123293915403310080808,20991059110099217201315449364145775370896417506500910750026170489076228403726606333525796270221136650177237335148894739342123,20991059110099217201308730129718960571124830908788420369672988244044096309263430862322227219764108843406692215198105739567917,180786690887019920381739585985157636912,3268310416200443119517873316658,233962301555048275485372872900047577907,233962301564954213651331188545892688694,3248480405686282557185776165687,12283359695003922373087546697964693971963417495319501858239339522914002727891500965379683473531711,2308641082385991635302718449500093135725378,30994037522089836995798518816285507,568963797081644042624953122219692584845338142766037960278949043569581976134975548632613574004588928934724,625545030881890908347464339766324783795350908905939347377560855269950264751597369735265695286747397615062887149183814,674797538627334732157231424709903599705575623468535287421986814649272184581466592342452130233320799935235558234760007,36030112684213072837534056348395449283549428477487749088762770908884240992663312143440319876286816862500695138594178090509128,29856964820279730161299629932979017,4716002118273402929695703647873365163307703584493705473336109535183942475341685864857854814307937816095597386,2562387610756998405077064035091776282499863182753929443862793803037868479186621228726117333605643607243193755781805744984,289791906470754029510015992413751485273,28559851264039846654222670534550363,74125583746306014296586458856075011195848450563143961476703085,134831242885678234066250264449675252565867868824434,2009122805207763683062515743160093160612725,4660951428426991653852909501033238200804767680360250029547593810444057004396971069660357292395432074021020534,38182514128555773948878145422502193524719807988527932652799850080078255880443434968452886786329488000912560595831,38182514079275647887520297974386609736940401596995560131996828341500110602702878799213700239043777805924715045760,3644649025912854795834472440705,82372746414469571796618530534919177030181770186000816818642264464668421935950013764131351209263953826826195936130,4610032300084012084775137673595114771180684771741209512725134983840627356185169137645034374769149041242763992197360624515,35374939041074595559646182563783556,20991059122413396394878381929024002889964278224445427022922849514643342417884008472664642884836122730778969107820726831915909,993848158881901505218739533760214541955515054213407622,3479275619725248328994404160306048305324991367,2967430407258006159068145383198879702983560,1287211731688925273599216377685689891085294655686058889,4475537111060823755150515471145089051663203014889661388726815812592522,86751195273686809563120539105712488384909568893950074487866735531174017781719516505730219594864556305806052705756962656051072322025491573836955768693643,2608810269265688781118967317738473670410922052903983815810412767734632664231158668,21294430418506025786934206514259845258726553107556761010807693,41216391921714895419078755432702862,40891873363220765341768491141440399,41979636580850028683124861942751009882951433947641097667359054817466250937898705212083748012912486783528325811903740646630288,22068856289640741796490969813885841,233962301564951795799655930492403622816,281816538674301853677060103835632280481,16458891953818143826721147187325968373443044258,2308641084900911383697794528023898035069859,38182514128555773948878155369695422555037299497767693804275471679192174392042336098201854303171517358532024443812,4287251065323148511068148244374499445936876672922641736766820788282169999732473184049194871919614753922947807316763845544,45037000258983516893030204613916898416990672105047315408990312524990758654742434512894892452561849244735945615168513136239532,5084117238639342385668598431426411579753881126405683496169320098961583812214151201304603742571972061943341304872517608365,26936278010966315509361283783238574,2800568349818252940961511502143464237248794856058437719642466886826510469248044427176672912942887658113100065287108620212205923705776,1547539513634769975327450011969782728191293735460512690,29208918073456638319475421128958900,5084117238639342385668598431430485651585133292814112320613672486107216817336332646365117303392442548934186460459558871989,233962301564917944105729211209777718198,70713366194363820112584252539513753218167800959436906479854520,341866253639923454707215725939271417139573792898047224836696009328206975816595626778644660633745928732928484916953304843100988347,312791155337426099838421103559710511948271191382458299920073089087142970978779481109010484827329529493537452904784828,315254232085235109345185253064767039165240974611822974175790693968236782993159403120569631411912926333089999178802109,315254232121984841896092317287465749336163163103795570515488190593556877351700531924817206732557972300933046103811006,315254232085235109345185244914633780165843907204196988805397635126439525048402010308284942869151999574427687983358911,4337688096331189506797021919448348805163742484589739702430673738835108098934843242554843474852895703721801443808464970688,522115065284854441739131019757632838666887207650183688517923844338654716069445033198286994487986632231654828275770305,38483182627592176433738433217057613677659430744456858045232447314767490547793031571147270740658629502196177281986,522114764616317324754614755345456156741166817094582239749554396064233633675999018391988235048070615715730267662558147,312791456391284432074672792558761874347693282425468340648391760204715647244269932242520129724361043503905125779481540,4660951425692827997184113786157009938505090361892042771337308013058816932085811802284649365145662346273858501,4277166614813527636003534027401162594440479691826793321704456563820811248052204994710445832085385976305500887932465161158,315254232085284384550766817493768762647364846039427966905654912879264253416282186643138518240776983475931672320517063,4660955911744899035612833388943834508836474585610234133652916959115930752230315515527000418180470247314793416,38182514079275646952924112987060806748143047033690265022503107648216253686576787467550442864612478974213276935113,38483182627592176433738434212007635922336696410789027370358342900868770820369381853266918741284703828266539131850,38182514079275646952924112987060806748143047033690265022503107648216253686576787467550442864612478974213276935115,160033171207919969871879838308125351063459906745001364308147210455598314596636507266363248678591682777749830668210234561262547792497783972812,38483182627598191473482277526216273516525124770840181516435741666291162459176159551964589570138111780322086593485,315254232085284384550766817493768337673719664742177090190197537169505007519555506110435758949599885344702667574846414,38483182627592176433738431227339694393331233588226504053511580285415601334499911453301407812367862421895187112911,38182550829014212899740331123259987032000976773221917924219731848911093297230257751369589234771918428044943008720,2351395859536136604355591732486690558349167089064362463142179058963858757941734762183120194077281402793716939280887985549179931960273,41731720415031522272892987786789226797874302668086295190510814714858133339677902549361634433202299970682567830901550104028118,405140058757509753614143621360723757325767934424815135679319511653035630977473946759024869971650548082613703063741408,3318907361341519901607064546187056480104174428658136112447979452659510649447152207084810208491835427414787324887401866239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 867347443336610001205097794200247051123578648295664327628320350360786563368190505501267896017133859224057300033509248189792418597894567867274187909157252885862715525313673525333415208263445216523848518902836342380819237387325180583839333048720896107082901378496631761552879391100393039447946150357137967171460665801307797189689040676621415187191582460019431030554209303981816674576482754031991441488981554865318897626443059332972238071342648626303913095674056753822089369711405194093129195969496003002832785099590354500116289774728102687747744028477302149698725713208495209455815958247745857501503143452883700631358410729421822360998346645481323626861677182410127584066650963048276956088325858573582475392418701853533605135553089019220532499818083608648163464002586324076702122992902702373766851158988309880675914164054592702472915637711521696173784806891958118671240768791798690714766744937563873369539539235734229822426448622528869870736242025945480326243802874520612260272649882188730300933949036645493457169111102391031720876485333380938875852008950102879122675156755942445064764886108437170808698979232969104082875433857449519373037850757737208823215880569680433105286357632254431175976987209778213832108368077788845678101598364187641304842623339946646830832514545178472739691935144788708092844194934450063831169550195386754336809326682771853345271935102471348844923479440288304732116464170233626577171909527100230553618827331515590476319485466103126651870379921574702440103323881570971827032063422924812771246730527147569837580597648624593833602085420787905079500361837643963722699998238833171958641361068278536544067175355343794609105262810511854004499681178635460420593649389330579806167319111654410801205288455772501677386360530234859735498209233327501171136313113112577461224615425477530265426934331497466746220233043119249638994600280369960107661588113549918852987266971055292121165970373036003378673045002403760046229820064782751803837179769946756626387694375527140163708090275838046034020292195505855037530052471021948286146303216976311070607070022076773495805673137448315608595275511568253506916210014415024821033223344965925656850263976207500119398341913199572541934878545842860001166178583301033897084957303529011619200788130482234180336644909271100853206343579178762935714708312109772936747749046047340406853075569089617611885723007971080180647338700214020982883846882888736039479618825443517859884023877428166526283931143194473815513172187854096401890546078396319172715880785004124388132057625037926459432715170805662340515352283954972193199055123831872188582026137807692702661032194516786019972896053776128541355238475296566713398130867791190955158930186965746581429899289542050563057564625657005801594761260319620869389289113237106400948478126306640472076370332050185505242820117742093571929979448269821697972399061146113587002324568133784875540641986355885543088618687833686455811330749498739819958061859029042614923828480604423938302453409622712073590049660637248804866621190914132348122665515829332721839352829354946542572972935378911578477789596376631086208127195882410775152212598049056743172651299368588883334786141558396740888243646608869059855288)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5084117238639342385668598431426411579632464320641575429236853729785113880549000773863845022493733786334659787047192077373,4660951431707867741027427387591996064830662785303550915966590812621673748019872902111765154735877954746819652,55317535860915013011250222674144969470770435725609047219633602146562489273090712840952657958486657918686441088210,1069676919372557115727129191710,697767858859940210727222481934636820011603741225448499563713537334,312791155337426106947753656861355970992050785924362321345998518720692471241355604791144975797708828472832898631836984,171958756209760191904382753605615037508895786396325674196025155016851710709166933260717289942443568222728100178801024786740913496,38182514128555774482887142036336550577963400423490908338947152183735021267131446741556657860884702022376777426265,38182514119592420478717362556423679397991795633310644324999465515605447935375447577733844252959531001472086025562,38182514119596248167485732827291331276889251470700012371503528637369193033936664995482443160825172149531876369755,2562385144524194609871697138331673797698102383657290735715320975505022133418363006889487929106912849895243597097902122333,38182514079275647887544742406102623569975622945256472669929445962224101837710512484605952814640937846398915814750,38182514079275647887438806588625579557904070269111204028268541060986925039493343719850328269221422974075653956959,4660951430614242378649847690222927534808899575062193840739221545914346637610630963494101911723051871585281376,38182514128555774015639977928637470054052402198901383269605537918217227841216095030446092846369581704853820908897,4660951427880178972670088138284480177627562103874438410442505088080538684163308786541095688699635333555397986,568963797615653039238301812049879745012571252975479382655945207246506953027766366604734061954751843640675,2562385144524194609871697138331673797698102383657290735715319970899001310383244482127708912391228613837631204381381731684,2562385144524194609871697138331673797698102383657290735715320975504998187444563134925085702396309606531400404131217778021,315254232085235109345185240840561402523226552817888052769119295377699035753427438796676818645440871891856551567271271,2562385144524194654676162271957026328655230089040277875517216247559959606122071383872140007439558692844046860708361643368,20991059103942202244068942957213071750742854726922335289752441766316635603218904752093807404112072882658787272567922643543401,5255594769605647485516767106051336138015448374076229455157283906315150937354450847750876967393350992256941981062005892458,5366550819054694338978544882973340554490552919861860152974226300541506889862986992832619541167106914701453445482709886315,661253098997324129928010504675479050312628782486334951746728505235390998286883522244816964151064581978658764713207148,651402597448225510124940744650443146861358847668718590079741431884329567844009219591963397587343353068457107715630445,641552095899126890321870984625407243410088912851102228412754358533268137401134916939109831023622124158255450718053743,3349261682015373974552543756655433699569848219294479754795874790995964986826415670592523989769175252340888312838474540400,341189497622158576710943570598282165115709683501247190334041125272366857502325758258326519649035332750119228222230184808406951281,79967838809709166571178211018045850910105599758950772180769236376948865983897133730564382879687019072101135000946,20991059103942202244068942957213071750742854726922335289752441766316635603218904752093807404112072882658787272567922643543411,2562385144524194609871697138331673797698102383657290735715320573795063921302158741717517365753632978399476811769132983668,41649088418933493080280202885363550661993182865322051077677182153447215033814548339676088809220773902211882575759663545034101,41979636580850028591405075826180376571627702521813356360776038574978003810146514380679069107597621178079982969752278918079862,312791155741088583962596889642060082729812048543644500163842663528646685821789779296579212500075924493154584528790903,2562385144524194609871697138331673797698102383657290735715320975505013153952303245823287713663085556925274638108638422392,5366550819054694338978544882973340554490552919861860152974227304877784551001113672058898122473044137019307744580125959545,2703812178204452702422282315130,2562385144524194668114630925272636209585129888236871315550632160561033391258230453488098140525723210348985204768640181627,1408686130622419114257717499539369851142844136840666698478218040498877593281645651564010588996948485548886962465187207673517088810364,341189497622158576711200442443273119923493831401988764986281354871482362187935933301719385871474858277494652139515788051267822974,655096535529137492551091904659831610655585073225324725704861608952821761392700444099801086479731833937636871293216127,656327848222774820026475624662961098586993815077526770913234968559860283466963233655042199338039764719469319191373184,312791155337426099837853654581503149133069138630040373012124019885131264922549696377299851029105797570970696818992513,568963797348654659748188051750502031741377238650141317361363611003126752049988900882153993201881582773634,41649108596454904383660103832798115854872147375847856168401701316806821708408258034749645227306886485548591455095583420818819,370973870057716613332058340144273051610989096242006041330634266542082780896889166518438293016922882696127038816826498416694633860,43053832352609464201353356132772545642622553080432471696648468112216502589801060093622346191108614645996724505141346067129734,655096535529137492551091904659831610655585073225324728996473472481400332464229137526215289836230892140543031023609223,5527941436435419700382597050981213760514045825473635686599586211796102508275701622337860183751564922177690913141665408392,312791155337426099837853654581503149133069138630040373012124019855194594929905774173632317212138211991955333030454665,646477346673676200223405864637925195135723880259910409246247919770643740416801113935890825012749243692126803362686346,157799504936670152450386814359137446630141792585605134749606850752361252746152214561461689317636237598926931551522292327636493112562753316235,11539956782058857383999221756226517820562179168998741593933568521472117325488893130810313778769811574533674254837030756392157289503630732,224758866656787177890728812384242317940133826112727678083470461552800262550838123901356305498645909522790118591862012672435398029,171958756179494520783412780705489483782085465922932946591579391103214908565973273904331999315998813053325427032168350753593861518,12357666999155939558452762451595616453863045975821247691483811604111231975789518541396250102958531206191323834640891754185656166332343695,86751195267582573556959440668431172110432155570153889963570131783337172538063022146380823977975145772153473766516515188473361864739618145623591474013584,2562385144524194609871697138331673797698102383657290735715320372903255538123975955524038495082648454589793408758686262673,1073202298179179414994286892771404388891070657613717764844985268047589902535718424774828402443385642183006264859973108263294667276643139772851602,2562385144524194609871697138331673797698102383657290735715319970653754121665788102027072872612373942955838574933020091795,646477346673676200223405864637925195135723880259910409246247895208798853024088931002188632774318535809267662193796500,2562385144524194609871697138331673797698102383657290735715320975505049073643419358537099460109879468657450063100316329365,341189497622158576710888526631498503523823332592420052514104484410382190757130541594279824767584575781275193744481324118277465494,5215247115260539538803393368988789077479046721063272864734189239895327951944415805866926007784108053007687498396736791960,38182514128550852534496693614073705901323310597598840840189679695689582797126947378090640535449187605991099835801,2351395859370852417397789648218817509606668791242873592222504349879147659291646600868447181192280614062681069337955407028263179101594,2562385144524194654675888865616428452164609417514530990754579286970725559367545443844394935986758324138265741339173954971,5124467356060794505786752420188034746789397526255720002645864277220931434608146700003281440470101119050729337490809922972,373681555305881471593365322529841357717904204530774022021920025346913168329755005295139897590446452215813315020039691591976330653,6110449276794632150973850846842877750176868507819141883232565742482610374593567916698500814652109447242032542,2562385144524194618836144367411075917325993309752195616406709048696146219723990862334358119595312533372321091538414314911,171958756179494520783412780705489483782085465922932946591689967334343857400328136921610314571472210385882994955731004732112741792,536890516939954054914922361795534078727288119804725389043713864255953657203990619202463597556134483240568854602163618,2562385145877010250961147213241683426276717897575613254619461690130799815808218248536775865334728128362340398381519709603,30493768945594740821266965280149895885882864104111128530240141003007472142908279189193739159706908641980325215399292067489189,410065309495309324949731624037063512305245444637117729238558134783324522395105667333703035245009041964427894251955622,3022383279438629872745517452155414451462117715086007496781181329674378225925723499841870271586552265209022753247070579319124934108594,5094227547617755391515066594285597288508445076601831262586067188979130341398296822380245167160208450332979681271771932136,330047522103732358644606442,184820674540638012120461715974978472443820698398832031936658333862558261887133454187534024337626057862185409726828922816434382323,41038396957650106985682180645665800344326285828246462003925181231734709085793802080853229121592375121402944136702,2814880214030040439580680108675373694526975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 39095452014731603317627572765552921502068720100889567956307246206624949002514978182922932826543280441164066695023503680825247916857518417878584549631370923432534931080655358517365576784571920160990695677864510819790958010868554447891066424193208325202098486893870738406239345167440331180844739281774166777360706167953573830952659062923523528853247761315269952472932376436563550729526608726585604073942989045076571656086446345963436961662876742871865666471643711451443228697550155090898271362809033560439672901431004743040052717342887303347464858237068242946941010304673909043961434760115529780273965157880056452302772596984010952286248812212886201001773054923266867871912630204313224195963048216634684985524494784597874340383680353588134689149612912960376060671544190579448212650351408439830531011619143358149654345576827087416824483786390014074564133197936790749497967045859688035677570453955914939215192475333072353649381618832022255301671525730858953279533458355089204854540515076271741410343939521258402928382491635100529275795775249160156227718043848673598831979064169192807794333062720933062124477159316189980218586271696616470074636092728318247986029522793335725736514714361180657826008907537101998790054800900146244993728482169166455632231251361398480951929620965839465339644435796722492096036441341675578168857391798872217635584469856142529925027453646947918809335906472819967506940533942403730319545505871568586925800955675556582901733882418486622024448287069246152010807700272974611540606732612295797256663115103059412195278101570613596290556362111958355626401329989058654609918886783884629863549586594411312508435351561472249283478209457118404295835084136734731342248354122182960745535683004297906592225082570770911243136994025429857986954339456327286347809662486099287926474151842267356327514486077471037687494168726328603160249320326772261379432631998615356766584991415073128568612143118511397247391925336905278041557691185364209496471770845174515403972555226908220689354215262129410316737264737204186442437728739415718022835031069753299916461688364777371384271241340412744298501673415956904485259199720199459337400757353583489283992211385109698677301800414948055495152878900217224329497526572521305330359978440237200796281395915049321018289451529874538282174170754951967177086936221412532667878370002098110873411972369535072166809158032256561206541098112650485122933051058492647996895322470250473737277032766956147302246689598424793829723785444993279163479618225348622682099986407057063450456380686119502248787555547304479564827471867747119989060524366973075163062772931768385696360803029540905723819272257266910513177208387343298714456021982489208144057184150417344648249626674714315422291093610488233921533441141173558612921537055257967984208725643044318064436827491075643448022983996402474718628654167694814600401784269528855772321908600143364546891048709386415912912490216488455577500359419993927449356764155846337840007466941862238112454499837088546094155822024601611742116320505754142290585249830338222408117544304963122410953003323439389389991869768732112864122281905098233292786779061683606511183951311045659594923317027881272215992)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [22149352037469993207145076353443330,5009569941119397825400656817097876018594517313018366943838523099576887400054162702520209799558516942223550235,611519768203051492358478615368393068676088539186812371074038464303819262701924158022486547782277093500742,41731912070084651855375613765838068846161379548840513736529521722350665198339285751103587221132248405590132722892388958316361,37682752606189445923608942510149509225466366735192346063393281679641254901874561131251095587595573201622510946647210090145610,26936159154215434277492537510209358,41649088418933492823397158350178446664020787285402903908844739080632847958743575050249763463664275247069388536505405121079208,5009569941119397825400656817097876018594517313018366943838523099576887394071744295465527697992731491905415090,5009569941119397825400656817097876018594517313018366968367433777743270734154478305734836321588162191574542317,22561097320111757633843981583756643407942007908539753898824355461120673463737557709695666124798662950741882588744280359151609,13287320428480541795665318821722103163857296451620374591629380609583989780883891531699836750438922099764790013537960661332004312762324024971176814591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12405882828875259403112566649200169788191841206311357214849952950908871813529056714571880643663831045541135302291428571543098635569502308463124615555282333697845611575134572134323663993151262365505806981901026029919148384776842158128805758874247408666495265445632835172261209742971195275588581849807711237359812252137254246988213472558164819376134405742084777701954989034526266156035698807031134454062872607481065875624246224795673335925715126187983094172271460184772276330559727015339895888532888177662316400939778828485776878435106157881350950860960872752460567368367694430311711790302485098197089799847856154626510476835324047717658352700791628285529443154831782679944381068174012302172260066032272801645992561527354471992687941332477840105413888468755575507836666276357214894651836393316703768652713179655161194067712996402763929492969820163695265401469216390860691204370907371742838571120416336884037565800691796509727597032556503674401829425822713040111983511124821794833273597579519998792284359457804132126615177581241875280704759859104398930883335529694838459191478974197537748679525144264803674104880413774546020883588271500540978566533603310672595953883562801984901368543919624095106665391377172445389886778566391985020127882840406692717626320559018351238363937666665493594947251300412523146687848613425864782701554719308700608421668330033225014902904083682132857636728232126228421454542670920228737842973452893427129910829788217600814426689491058495058145715660651570544901463052405202006704244136537895990153325827945541918508254038759577604112016392763069995772956231168956397044555676248395702541808440564049301319501737548468173344520377752960577579178904150406663365842977070563435160500012969460161611092154655155937750778956623252875810339136016165571142832804778859900526016569583335525768958565606622028275277165150310312837399603431217102142518606444723191241158316409058796720237076897007103445090436757447292155914065054442742982098363421417673398147498060355972154219525766507315864885051020209310139249956300659425747822554700778459503719827107852580339591058853572370789845729126684874995074701627527112553757750952580381545809510725693169365369224364472726543958063501230119181340477096192549807967188573843986682160546485656900039758912788296305630478177712577979950231408726259479870694310562656202888544695959274486138786452733841637652623540299529308175042609725851911308636525450494047678981670028087640230088457602082426693484597384437284374872072002906332378808780063817027880146472959992267366770266969597030275596091424818746467470508856318305453007534633527461345228367133132532460232648458976642354220884207453231302425578459718660227558436909690993507609986200375566238119126460175764534020496119251729027771235285942995066430292040877563962261194577368309892324776776504178773792)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [299840168737747357309643062,312791155337426099837853654581503149133069138630040373012124019861186021694986974710674100233135631534823809675798840,38182514079275646952862994944031146134407853836674850221206545393211184288936845438640480845800879201762192501049,312791155337426099837853654581503149133069138630040373012124019861186021694986974710674100233135631534828208796051770,312791155337426099837853654581503149133069138630040373012124019855199346014570791485712954135066424332930211343608123,4660951425692827997175658562503802018360333720297222927393377123105516219333617787877484784912865281007790396,312791155337426099837853654581503149133069138630040373012124019861186022096487501899790800232576604918620448027158845,312791155337426099837853654581503149133078185328777729365741956108020114655949456062666281170997102798018193821641022,312791155337426099837853654581503149133069138630040373012124019855197884111432932729064052552288840932542939184343359,131005322204233515099745333174563955717171222767684284899193014926806301665117637412620300747512852461126119874574305632583214170499755125058,312791155337426099837853654581503149133069138630040373012124019855199346014570791485712954135066424332930211075172675,312791155337426099837853654581503149133069138630040373012124019861186021694986974710674100233135631534823809407363396,4660951425692827997175658562503802018360333720297222927393377123952949981395652202265212569021243600494766405,312791155337426099837853654584487210035041626567562583483299184928519892757484805308703709102032954355622520949942598,281816538377208333506765045753231714635,287035627364606007231539897196882779243946678606349439314160155435988934270506138333586117895732805924271923140725864942614456697,69453588510942877086230228168755755493063025074836647760492860476272763547655197033433801200651839901,5084119701715686570271008768652113751815366156464930877507699098486904180602810594418925527978465752260839972464631064990,2297891170954205177217217210783,312791155337426099837853654581503149133069138630040373012124019861186022096487501899790800238622562200292294614165921,2562385144524194609871697138331673797698102383657290735715319971119674680129947390481074497674695542903085248617849661858,312791155337426099837853654581503149133069138630040373012124019861186021694986974710674100233135631534815012777470371,620619780107341598445929459757786632158707315540534050929905282090825725558732290863736527101392289323818011680942501,20991059103942202244068942957213071750742854726920525706979920949868797357137693135168651838220987630859227363430827296926118,3288119874385482498208415918503,28559851261624356414425208422181290,2582562669242246015755757392808893627733038455304287441492137060666796331604927312562378537566897298710954864118658607534,20991059107636742175827972852247929383410130175332723900881976930768031092427238648550478709118926934860522847180451337054639,312791155337426106947586725823240804771703102032509117346695357218864653160727105354567948070277267624113907058190768,75909557226675982753385188546793928403466644053150922275122476741964704032689501311882725797823661462234511550899,341880301109544383941542245365169171731545216897759637542007063454856174613444831420794208691094024858766047311252000856120338869,5094413475834494589888188918901912346200686269489730538737450370558989156896579049024224205617656310188458810163064842679,233962301555014424234258105368425572793,4337894956863720577812886384408874559136219153220909646015807440031553152721213787815209296720837434335114199425322428858,8791618351080087189070755998646500763525666053430228270241273312820454826016396572998322650424092454844812601491633918050381034557433279444957637063,55317535860915013011250222674145013936742948276091202852924525344963604766884748799150884084161090347154351958487,312791155741088583962830549893248122472867966736093040622371572854623785977119609085214376826654007870930543502797282,1408686132440353327345359835100941720814529814629798364142751037439451485181597940479888340488096414236989692280457954946865130744298,2846928772734400763227615608813700814156523387612221732616144283390455963637849219920626404355771408124434859557980649388670281605404430537716820209841047748548833875514428486354701899037216703459817800561623551591674128895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 189803659337945260268103680969766647479810315458013370357455061816035704117914887852491076727766109342283343099368232348549652161331933083133980601496116452546003564161236332648480958864551147281552366767628664581021191178764978705690036292474685383319114639673124967280899009063691496895902990271190393402165798697243195121730340761057623828818111309232347206507873630560376653643169996265699236840020157612033118804117030299214173161542227322503387563417492114206609436444604848681495728758878035459598944669675297241366031088274628520067028536420152719929104971215077645684468947756191606718490860248328408348598254643641475861075709830891600126063437664425206705079977051091240129494602790057049826475663102342099753447880141319665790049106207752906170144777923960114739764621589544152799815969090168919119697258311270370352751089451835791746743136189021553555174078655794966991286513510622094327943563556625237822895633971253796082221524305485468563672203358286727437139224394440796575337375702730525811578020855657778328523948064006395692308148834649990639074945774977773434121768520104531609185778654639254537105732767190516636305744560930267505608782970366213116245724825201360030709416933414606514479574848311376937267465855348103555973699610387155083560537582343088505561952331015548604979099920900331109253540541523195368916110794006282177968326117661397021486308150602886771290714757869641053360536321528190817983886892288744836032002255775715006147803431037142238647340945869422785652343551434246665780279649131326858025075140964660941425319371827924010230551331271871920617059215939970673394822584756520298280279421153352473460573473543260234764933423786097099403285212798905674390586383734742979085717060507039367194851075245628856953343795395695359490012544847070283317648629421289167072044078813573864188285026647920733297546746588759971246115207213408780908599685295962885537954357543143637589613029545405051116839369376721146704257274340019176795437707955948634475833296231508081896455722411380189197687414560588703010268855312856996027775310464008263141753534501021258500920070174069738908665949017265457564318440391063648287119947212264913094557307462014191853110707949679792108644819530164830787706070095411805311678437490700546506496118666010921688579565109369789020451667277074995468480270216473335772153771177603501859510598565914120746728809430353872955346039196053104847433892183608081537514883423641368801405003015209283779386644620004483038902380247754754586057029063919383723575588852225002818269972196864258409345863564698172363795988813603309212040913589378944077536890035654419855697546736969065888915686286202339866230937999412821058673175904311878271225398027171874669146418488138695284832165973337157464363400322785991327335356738849212873839604695569638951460220276116929620694525217470246039250752113115679250401842556041489866473324081888243216685263708258292068406505212838355118432673104096372113513334708558776545197957320608)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [55317535860915013011250222674144969470770435725609046817825510340477506262580222164374739792877203413448635034181,11539956794244267693984373588147385986724032757151856632559848421518944004010589857968994889042931619130885131653907994851404645914487367,34401264537855543892709534736853686,312791155337426099837853654581503149133069138630040373012124019861186021694986974710674070522575721721390733457468089,312791155502564727900530620862631770606033326492966999029059080540847350515094126080545559228323336864448382219954874,38182514128550852534496686154043004894961040139021595659220376183821816237700927490226383464477842739934898793159,38182514128550852534496690132750342629934761476456870627855564026663952001972545934803683145528367759344808340208,568963797081644042624406746593754098544142044104743842592204074877741220575920456384107511290936671972239,171958756209760191904382753605615037508895786214178223516190267143934188696098292505615003501774640544649718098860212535972440980,2562385144524194609871697138331673797698102383657290735715319971119674680129947390481074497674695543936120942140284054421,148890736813848719476411306605838085014,38182514079275646952862994944031146134407853836674850221206545393211184288938839686361584501115189396340528491416,568963797081644042623981758118139894819386548671880633691462152482450368807624602682283020349838855351193,4660951425692827997175658562503802018360414606720046151200457953136233424595130734635552922997292291395267482,9266303372396970550950340398778549380712941937852214913917152953863602427160100103885109152676621476824198043,22554891214652225171886366141819804,315254232085235109345185228613869453248591923168500883708365876850712131111176326728736508279505378266305327874026397,36030112684215628106932718255006576575375483515576079764916549750540623018467362751205183978043230970752910886278445205138334,28559851264042208053658880926198687,621876644999327952867210561389393596948325960630976259298321656234845239990372075251794168321773973312252218412477344,1547544267395486308160693393359642177351295310600711074,94535325958626159689721624627007633986045371785828786851478822681641784660227873479084985021858405607905695038191891699161992735034915793830,281815158925738261788119698545373391784,4660951431707867741039364359463539501799088728746191272822431687732274192605176060115769593200947590659681193,4660951425692828094974274459623421329540602874042015439690853595838111553061591426852715321129765074179828650,4660951431708068002049679065445549059189803930450231988560916178980655665594835337179601443311620214084447147,37682752606189445923608942510182871800686772948313250666878055411676627814844148300071561967602095653099205049177515797621676,4660951425692828062370756512872915562211893623632071383083630308668781627618151545389141288539439275941407662,4660951425692828086818173382502920398192334004434153662043372722761608987037982205804899570124217715437710256,4660951427333366291461403538846987087245957007557496200610139301861422978782600965919528013054740770811128753,37682752606188694334920567954266327549033167424149061982126760336712629635047687850269831726070092139121882265802266661465011,4660951425692828037929309950475254327749637482611488301966208093460868274713445889505975916912691561518705588,2562385144524194654676162004877163409952236986789684717974591032699703507469253447605703522896485445842081502802647034806,171958756189585132967994797880975985171136844740871120370745071140315210629222535665213329496824638962774049773347645617661389751,4599945386497735098096794740012555105026892326403027920065578043332206385171562592940481304427920547137758471477214161849,4277164151736871524389804075794051405299543943074647291733794781618293107762529810586851893691106407959216375787736378298,63734712477577798431959809001523750007317230153226227184374956605152946368776759795863946290077873127439510645691,4660466868015507106100423069246976913293099808903537120905868412178835263434836122537995567065655613878533410831768595388,4337894956863720577812886384408874559136219153220909646015807440031553152721213787815209296720837434335114199425322429373,522114764616317324754614755345953358531125350354659561402502986388178471284947751213745022147648278067594573822143422,38182514079275647620456733333030145882802098063772445705480587147643038015970214528928803403731881560641634413503,37682752606189445923608942509849103446017659737519382579601702786404337445604547273607710069093338712291680959211620603636672,4599945386497735098096794706576636642764972147609499160039676828383452440143668147061143437188523787386612698300744313794,341189497622158576710943570598282231832707504438499396836340880149853882284219723415346442276730336242833934189074303278060252099,4337894956863720589012431348979154463819918865709378784764995627693494247532230799375826474344114682772990534087883205572,3000315644666086284071075687124334962962111216090489027039758203793680625908530819638528638286912186387754380467258453399546313681861,4277164151736871524389804075794050907976307533288005136354837643912095419390688951604249154237094986530986522981058063303,561516770812711803966893876932011934843326669038704928568691864917046988891814685923109321795576795380648684392917961,4287251065323148511068148277777815385869779515552614135303803873204148719066495821980625635914205649015416332156093443019,312791155337426106127367712187701946135517895198360415097019146304220989340047879413134009973121576293621013770513356,4277164151736871524389804075794054886562198811581142379412822818478816223039895330385988677948910131806962623248062327757,38182514079275647854076241314927017181631538233579966914327138040290387832753751305020188147082713787650080353230,4660951425692828094973279813150601756256292109545721798010652683536516857626710498898929002135740007428762575,35121160727127232602670268503804435413060149860790978666398323812405667917055341479925813109622272983516221167691120899107792,37682752606189445923608941689963829626750830298205269552082683296872473442268110609247957916583185844678934836335267046075345,341189497622158576710888526631498503491226280394118499911610096325296816690085233156622398820647906346050276094947115390881344466,5084119701715686570274836457420485514652727264722313181043811585453484609483216316665954597571924891962826347388613012435,35536035486627599175277771178360669999004130991363576699921347063720717313775389817627822361886989072222938633828122006498260,287035627364606007231539881518395576875696838165769153416803123189362897762795362139644137570952804377612112998313974657322167253,312791155337426105306647978791008701934212622923507947576233392696640937587862304545120267755945403006763465221188567,38182514079275647820770703101858169662095973279197056550637783107176545158525721756641242897259359899892198779865,561516770812711803966893885080155840181271014112487682206204509122920563555559688467671119213101994433995509126507483,41649088418933492823397158350178414066968588983850301414456653995258780913435137392823816526994840022151739002296677724957660,4599945386497735098096794739951434079029192185031713278499008618324750909965845046954222548954990368898262570754111548382,63734712477582446339749972901863041574549855098627602669415604681580351131315380945987244963914723092940684635103,620619780107341598445929459753806832069715941497131166544067318594419549530160218408514393451228356433178902629821408,15991860620634717729463185430538251114252820809681321290718540623462739856933395729226197756875401392465221165942782227725353566697794529,621851092800940850260696079677990410593970884015527614524619696423325751068727047565113258390780909276345652096379876,37682752606189445923608942509849103446017659737519382579601702786404337445604547273607707410393958227216115106510133027515365,171958756401416475294420092359191991580181484331959522840749743053482016276063122787720666937886713332576172238866118064725928941,37765384602288226998477925908246796019879412587761085559027618835557038701293304405007603478435293279045511873079332967656432,11539956782058857666458663346478768290265809316079359329002461804276659808808744805672596672891593241264099130138180033089584061070027762,358910707308770273181355807607877938164,3083495735489710713852114684101017046670069732558178677732765038369923194832779206653746738029162729640609780637849722926917518207992,164838389302217861320917777470398573562,7742710838173913799326540073164326666847408379310452415210469552877130850179639461391716867979856954625081381452862513853982808102882079449702050813,6770976878199772746317767264689883312475742281613153611477080353931388336999380715818862347035551695454186494,164843095465040018753541421310323993599]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52114415284526352775699758663722357880728099813143241286988485650146168273195520430141009877605355037286184005959666874263170976248595003441282932572934611447780679140233570795721431157755650309484936272642669936524802260039621853674160469079728684124935845518601203656340106746756607933281136823981109412893208359398623311104552825357455009643180768011620420330050978652179326916731534470359758780921584460046747583412886753917968834417636778908618578419625926323726940034312331319033646269537424718624482762340711720290198807913847305216554476836148791702053474805456721526181213579841239622964721315238961214404564588903160298356269875238399512574643456615952462710395312331550968322220024397379270293311943524337588208723729460027548536813441889260868166771133153374626329427010310830672251560554428099875797457497126992518490570078655695378932895924718138367561325670770982003266177476481231357349621042003052260051164316609244658389717184648082171899946112342056955298662842123320086249903865351236356464647035299882861039464100369020476632837228634635457043590077345271160739024513838177878203005600472258378182182488060054429229183733195352733841380799248790317513025948934011737078029107123397502229526048269024184959483739187442620822865612599427315333718398520238904136321001068406661248202134526644485858964548960120681484124796269177113891627729024328831620998230220028320945583540954143464724383412425214536420103327011103059164865694910318633214607272487850540512635428842771263432814283660634461775847581940409786151576969978412671342872991631504388917260630367486830326936603436084574179793552521809973472082467913363052565722380649532340177488730733764499653240212986866370854869018443824172650920661590795964039703976783796396187791951014219465742032111823597986857647007541545883638185811206792689604858225338173369496030311263729908471612806449903116453432577768785541385006341358059614927436817880426808835187803096755380140979286086663149737103246967157426397949476632554155150152340899599764162348306653039110249147894432881285545226636484714191478000858902239850740168807527195612830944145489489903810635930167101576020131291822689573480415684415788365731391150573613773592168773727097719290092756872195740543639956258754512120817399682554458842361521817609262626833544265282257553682607351315579593249631941802507851982444657826625227915981846773838739286761892836406087596722888182311951328494579093755875006150300114039982461639271632807045819547106885861837861718059819300153877744195536018367402298577759020737701703583358403151979707526411553173009316843469251256153288008432086484834644295491430714998819816351490423808262012331011174715896448084077997335275563755591742541588676475524524554740857812502935650889177118753389894112126137229079359216352790422029854750224871643735933879359731422034104828896828297947662022640502162085497150210468698135317854392066904766144213177912841229838156015240116175354123165571193460869718668402479101962931481670778508367923859501679042581920799082874534401239831680126049798796908012181530567472229925656783668883741020474691301421633468358570204623958835354753)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18418250380649432011517205115317251,38182514079275646952862994944031146134407853836674850221206575331706849652163688019875879551702950219862358731782,38182514079275646952862994944395411381230667305610666929113670038874315003915799992738451054724546530227689466888,10589745516062325873652275472220602064261737740497301020943619602458150944587771258103127726033574934819057997966649541378930665918557448352909339658,37765384602288226998477925908246796018884523229448795479407952104986904243107487873192398305664773519741218596522704274304011,20991059129800971888201061338149997517044133666963482330119779204005757162016829447773799881374294990745412939246882661706765,75909557226677349885338876415947510061240807276969799972397545488866255517914420583694802479024996729137991363599,4660951425692827997180134714568853148557922389802355200195536693700148785020713288365508266436274220467072035,38182514090475191917474013579677075938150435446902940755880640820657769507869464099162719621936611957038897015853,4660951425692828094963332134224692942507024638182121959907124607323794306232851140936650441618947084904410159,568963797815901823855887132274413029965966763719482928632629612660684762442327115200540020599298287840336,299845186378374745615740010,562748083506387207102894538115335138248502840444509631140845434862298171633418792970818440688516804823816503168183417,169708030595540883737979620673616390537413312757160473301566240523969056420185513443957902440212637928598052315752978693012961909475180129413,20991059131032284581838386352876696956066828916110141842967493851954564065907884526118892015311692630307964297903732007480497,312791155741099783507561455842421893776215933710971955643286844921077580060976918214581929682462898195675978615860430,6770976878199772746317767264689878789126279224699606871397902006392427502990434638332611455856483053925936358,3722383904491637257080915191175879686806036677391075363516137233812792676592318826380195491890148821251815524827855432973,38182514079275646952899663581748044992986500217260893800001836596984005107357228819433661431720570844312059882768,171958756391323404693185886056574786578855385502899073597382372614183601166797993132594534776312273593085484136136134918175567219,1408686130622419147509022630425869224895473692316875044152927937600867041205345722465501292307138715346656758001814111646228452322697,3712296990905653838225418486063729106746534931266258169487756010685144185383446164778199626723403657038237936754509327855,15991860620633974011199381491035639125631252779257837992891262600345981875029543832689171028956100452654097537405168762293796265783307761,157804683679229638649663634920454298286222102590372385725124720364508332299216481025949351149223098043457912955745910260228133779276170374650,157804683679229640054458006866261582059979130391434891112666567193873851958038034898141806225886748660926999196625641127207773850169455521279]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 20711412446518475781965920588507999387536407772276167082145601538558775991978655069427539911452515331937295524045912834502673961785470289002596932966483154944880696234423291436491921104004723666323849703125716035528808436077577426406628437974617039500932705073483736041421772439655419689196836258644497672173001374617942610873965541831332797206706433473810065070420477256682074373448880533896971400558094680236245855691458014706593951251431752909382032186178416441655500202562663981296001059577755582571386240832039809823635780202761064240957691914925202678474475227125646505777167162695989794951413639127099536894417828164755963325923877850130445295053274587981855664997933611577785806412847941766624161331902240197992441116148720394389802090735950962222819386858226698455606825995861475843179430150196519459789309400942999882674013683230464509918566460284219680246231228426358995742022164585151608812298706586347226745660747574817394677218221355481324077547577557732186500701381055015732053963185471356226494825061805685811049362967178644875497138393761633734628138681831055431808183028741442936031831693282704989269402383572644748857990334424381767894022130627703694287511251221010662842651381829994525362612828306878770935149161344066443604368193231763185235377806726031566396308105826035035976318087996858401290657656279743234506359517620328538493854688086759441542488943257507714498186821087789634251532556803927474592158396169493865926067102249798940899528003822998140642137645170586939351697124902234255341069982590121984193476830414594585665939563499976777661571963837269589495490634261156934540039440001774987724654182555991472806258127809441502075809700973936644271930579106884853429705459170341536665433450404056196791447999522547929201816932933004356107580064742486620113401266535466624450947106164370135501126362373924407018197415113718105269121320791403264424766092745969723173900571538397728112308688179451446530508761395881392719453353576416191112630107465604636046356934463445602842108098811374743287125154553054864697710804768047956768236074999223907268654129056297129385071879087514849456033512898233008580465827463787146227366224494797216968567269197562956126641829634614269106291615443030883074498809547358124900966825920482754009388528076565156079537577279437397626737094482367124394005782313368864640526990466157947320359804430144023503801333103987706198082969482271060224906512297002664843335650065573077135892536177159335478298333209160872633703141485982092851890396497063814427831954124772747141829256290145060735759737923752202484952598370704369395152628332053432834736702905114311617142923622871869715823200181919761576979454586146402850328748528102512823079533299842002691318733950347896846479414932453857948541517839486557347969640358783500619804957269059225653791255593101398506726519889900866452)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [136964036937501701863752593968517297983901321868040977484050879272716460263264265601239343092356787166852778279539821291373665500372125462169,4660951425692827997180134714568853148557922389802355200195536693967774060956043844871183445688265178634891071,6752628889271852174224881243932743471911698402621893548595985412380406129183795303363355279398145380793298897,249804955202312116807818979574987947097152422740878365824684310462439816252327708926884072715076991440278818679133891986481852380,4660951425692827997180134714568853148557922389802355200195536693700050782369162936064115259644580706163732473,3722383904491949172892689840864790120730898902636377315770266648581099003780223660385912442723515351665640474140576165887]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 96706161458761683773802544652535107954147915045954038828305769411922374149455967445451320263713090073929472145265336401229140379670450066721277837740625381230927107464236638836612205862801916642213174707888183783438800105170753115139739704088746467914176433796551558724016997439070773374779258241982529835793410076856329945673345457057789862675565671291764787522277592870881589005131015908540547458230852355823666761193600043941290295630098018230209478104234055669818072029728903931768185588763996976100841932513523060113140014470770458669892174578355277156971040079132477804668355635695253385971160401060445957072835012444320228236456187832023312393589880961044246012681712244904716722546420025480611931469681600136980347436149070604738446660956017546181825837191820798123821034521871751531508819788873719572770684470971584647274373233633674374965658871112052311229115627271415020831449724783939952236033759692910114710948267805814965749748680115225991393787320775152224779753578691028719120000041598574374762343966890433218160701211102551677020623388240633198416287729222058570812655320764591355649626470480872275623485866429559076534207386905174537611394017238142733744363409942216591816683732429684119026290077258657150115730487014698412216294806080201802520707782192793771476063303399263450889977201925779479719881034728261970511809879781532357078977491830796716779101816188914984833683465531596023456002403630208554802265457506217022856480627317371834445577875210296158545090458317561180313448937622086470252723190925185721452696303759024518058468774088469341054246851090398022459394869861801440083788197311365331718961716251938048103293976668923826902903365469505935111117083870340690921063659568667227845434184165523645508408205745888595249846375000168771287430374269173244333859893403564290874615953089742972282510194060401686380806326121693258744990156458015714322800639722289166817144436377055886506441428631718722128647083009919801878696052989509085059999920869657510431597691808317896360371845255661609554144988826878840187597461154099694630233094055333511589194235389601756600118294127909507162283071577181338390249188104427603034987653988640628174322428967850551795739301475330306275221107946571786135830746236939732858109876750296892451609624972399984275156773449808857168597538908727157914790425404012564798367721816581262152405394582565377782977429806338456516371292316104445187698761704296356952016399112952147067529548702464351814921174625006237833601968690090086598177906514943706132420481550633499996618036788400051001238087005640455986476707207663982758354996934200575059452395226288474622325425909932322842359702436240007360655423303574831828286244044626716976460250934296467481426773921100165466964962230123075964904505291307517526971302699789568633207717844521233)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221253777206579208102198215423447182426971807622844414030847666154710119783877900081377161614]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 399 s16 12288 (Replay.Compact.unpack 399 12288 2033038145594760653624374913001322892219853814863941175834404573764377588969968028989058503352380733117182767699264641737544509160124168617310381537748857721471586608688128217066527485299508532236835125537163900741944796590308664299238854901911022141670100710926333551198078539554395515664162041697963525343906236288545329327220333759729570394022649481787909416883248594750089020309431386789126520334284028525967491964350456278872439943605696936033343036519112098714425172473496325096854952013866844436950738490509496775576887393694289931233267825106295551351228086916038497493591835798949983044515265264925859358291083275857505316146354949640841285972901054588968661889902912354377862963815371076481611211421292030413310285757132763074090959627869814001285627162954864726404795975933305765895244223150183745488475457774878187754133703565215547512105605549403582997386417795447964518195668525250256318682521725194005080753691611816848947793916522481710977485995964173880176398791798251869568001065329182233663741733294760290612025900781327490561732872551131744121959457461259279371317394749488911070906544470519953071243962151312200729492094130203246575652723778008238734041574024970901995100374178308486492701404052277539286408999060169587610864486359747460329053913848361326717571488832372112525729104246029862135226995459433546894428715733679806480652237570932429031695878054608776850263646069363917915185109436166564161440586675001179810017531176508636052160070684433556583979482811805828113957784397313748754644793037337272188335257338829011555248705679624318349472303377097053619445544744899131750589765211189399144184026222550827357991421141967571112814205481654659659167449556981497806963615629677121117393674785223701411742975305283596783064461231853225160583809089171587020094334953943943198717279942626289084894401326009297490546247851456553656424245628012994900472338054845279174708544850008928557348950846152429746834291826608970096470320440434269920902474912255760630553886755175761366343788640154992553006609727224575416433522315999240961704044439886232300768354490518207364738160304813191451452096180127401067330654239320379844535232104701639096894379660792273521245977211136274022564843510615974739825607962837011235382936988438911782322337736211708)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699979789313877437334934117248623116882062505056132608383385608 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12686
  rw [show get s17 12686 = 32566525340634699979789313877437334934117248623116882062505056132608383385608 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699979789313877437334934117248623116882062505056132608383385608)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b39 : f 39 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699979789313877437334934117248623116882062505056132608383385608 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699979789313877437334934117248623116882062505056132608383385608 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=78 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=193 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b39,b49,b56,b60,b61,b63,b65,b72,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
    exact eq.mpr (j8.mpr trivial)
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b39 b49 b56 b60 b61 b63 b65 b72 b76 b77 b84 b86 b96 b112 b113 b125 b127
