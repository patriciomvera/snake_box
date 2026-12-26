import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 4374799) (.fork (leaf 79715733987337) (leaf 79716807745551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4210967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 13745439023113)) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85216110813211)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 25841409253391)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250543155) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307680279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 100609005346839) (leaf 34638307581975))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 69823350956091) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54431396159491)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 50033618231379)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4325715) (leaf 117104230178837))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 48934106603545)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4325725) (leaf 4391261)))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 70927023611999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801348558915) (.fork (leaf 124801482776643) (leaf 124802288083011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328209031237) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 62129722712109) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 64329148555347)) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 64329148440629) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214324))))) (.fork (.fork (.fork (leaf 4227445) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 137996964552795)) (.fork (leaf 4268551) (leaf 69827243663455))) (.fork (.fork (leaf 69827243532351) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 109410601984131)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 79724190703633) (leaf 79724056485905)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 102814874558491)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4555173) (leaf 127005875364007)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))) (.fork (.fork (leaf 4407731) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 135802505322675) (leaf 135801968418871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135802505322551) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 141303955857593)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 121510330736837) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 110514274869385) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 131405532684431)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 122610245099727) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 4456935) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 4530727) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956300009) (.fork (leaf 141303956283609) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067163771))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 100617461096501) (leaf 138000856997941)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 138550679928886) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20335165456) (leaf 20737818640)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23690608656) (leaf 24764350480)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25703874576) (leaf 29327753232)) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 2810003) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3137683) (leaf 3285139)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 20872101912) (leaf 21543190552)))) (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28790947864)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 26 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 31475302424) (.fork (leaf 33891221528) (leaf 34159656984))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 41 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30938611758)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25704169524)) (.fork (leaf 26912129076) (leaf 27717435444))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 34159886388) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 13 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20335476790) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 19127599168)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 13 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2695235) (leaf 2793539))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3530819))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 4137027)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 26912292936) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 33891614792)) (.fork (leaf 34160050248) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 23691100236)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22885810254)))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 30938873934)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 18859327572))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28791439444) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 21 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 26912718972)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 4374799) (.fork (leaf 79715733987337) (leaf 79716807745551)))))) (.fork (.fork (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 13745439023113)) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85216110813211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250543155) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307680279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 100609005346839) (leaf 34638307581975))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 69823350956091) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54431396159491)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 50033618231379)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4325715) (leaf 117104230178837))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4325725) (leaf 4391261)))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 70927023611999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801348558915) (.fork (leaf 124801482776643) (leaf 124802288083011)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328209031237) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 62129722712109) (leaf 62129722662957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 64329148555347)) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 64329148440629) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214324))))) (.fork (.fork (.fork (leaf 4227445) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 137996964552795)) (.fork (leaf 4268551) (leaf 69827243663455))) (.fork (.fork (leaf 69827243532351) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 109410601984131)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 110510650499207) (leaf 110510650499205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 79724190703633) (leaf 79724056485905)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 102814874558491)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4555173) (leaf 127005875364007)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))) (.fork (.fork (leaf 4407731) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 135802505322675) (leaf 135801968418871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322551) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 141303955857593)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 121510330736837) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 110514274869385) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 122610245099727) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 4456935) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 4530727) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956300009) (.fork (leaf 141303956283609) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067163771))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 100617461096501) (leaf 138000856997941)))))) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 138550679928886) (leaf 12885450816)))))) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2695179)))))) (.fork (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20335165456) (leaf 20737818640)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22885302288) (.fork (leaf 23690608656) (leaf 24764350480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25703874576) (leaf 29327753232)) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 2810003) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3137683) (leaf 3285139)))))) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 20872101912) (leaf 21543190552)))) (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28790947864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 31475302424) (.fork (leaf 33891221528) (leaf 34159656984))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))))) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30938611758))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25704169524)) (.fork (leaf 26912129076) (leaf 27717435444))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 34159886388) (leaf 18322210870)))))) (.fork (.fork (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20335476790) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 19127599168)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219)))))) (.fork (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2695235) (leaf 2793539))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3530819))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 4137027)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 26912292936) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 33891614792)) (.fork (leaf 34160050248) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 23691100236)))))) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22885810254)))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 30938873934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 18859327572))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28791439444) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 26912718972)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [258740527919806058192113664,43893531317140859200334999466348546,2416720113589386319141960028178,244597423605448176702958263867608043544,1644360053834124907879560590187592116539421,186104251986542214890497141950568992798,22717804197570936019325552790081570,2795589178279578608743152335584827031729545696354209435686,42512821916204311943080085215842343,20203458987565664189559851069345836,19180040270022906191279623248289334568771031086,4536095224758256227553485590575,32886730854116157514563312765433374896712696565811,25151990491887668129870123727786037,334986226631124635566015799560618381366,22717804196366732980586534314741818,204715716399240931661029344854877540412,43567269502090665129625028923592766,200727545178490136053102600837239607492,20203191553824763773782839824879820,18012919138707878290834009507958993,20203191553824763773782839824879834,37930991825226651537637,16876876378826627694029421226234115,196739373710084838569004015051107209476,22717804196366732980586532435136774,36750328190895667417351,233962301555033768375663631139632320777,3169205089899514502266808701194,334986226631124635566015735788138664203,204715715240452891677689824394535899404,145237709069,110339657999,3644650234838908657026756776208,337644439194149424428049649083057312019,3644650234838908665822849798420,337644682622678749505226878858565652758,24989711405599679413259709092335896,147387617561,42269670743487100654289191162679579,149531234588,129667010845,146314006814,139865002271,29856826167367962444069992996016416,3347527697054309484932488565025,146311647522,3644632100508856551023087980837,15578396065443909484708332898619687,310730685032267724477960488,304677643984648196863725866,232140323415797669238149420,233962301564917945434128989302559871277,212692057929625910616795628322530791727,6154882267793533346930356730734165266135311712500276597042,3169281252668872079474821173560,196739374274607258476056057037340283200,25962752021863400093065534578921795,212692057335377215059369014069516308806,24015492156778941549673108508283208,36348613611995264012430942070116693,1860309398045626175760851655693003421936571696131947705446429720470669875751260530,24015492156778941693797094019338611,1644360053834124851057981014944967000494452,186104252075675106644611919399380095350,196739374185455023761037313553412002168,24016036828635119678110564402598266,265862232723678548598829126245079847292,20528264717921630841987060077302146,112546911607397776044286712184767738778019303297465,126335341702674592459981261980095106511304614840564743577339191082177221133328288726487527,265862476172014914599720371987679810033,2177945404801146162265103531719977605796338,745358899820014609241247434488274087610703334395908600,186104252075671479867369263687937561081,2548199869915544260666166041037451599155711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27603015780264198407333145597790138355763470416611154135667627477492636241532088418598931639833683485526129243014931342033988930535715258966957907272971595830566353675174518664155221758832957442207182445503264074099806920464536566902117178111847813074254361961175441161306621530123472282183441683737406364939272029513145170719631063323697072273352693526967825861083264814515011888106208319069250001068935175966275394305230021475956616494719809857821104567342066457478555999596852947608673786842258762875233721543959400523929685889319507537607639088696536406474596597436379086984989855998800131288058043391438559593378269543411457785977953533551941729859427005881881281457839485007897216588890603834569211836212286418969255960938315389708553209212446838782748830808030689488781053356642654023436071013982320262824666700986920446511041671716727855269518292533806271126961373289129883174644469637433040502839200360614995287201092012053663434459168245307948965388883380618572569831687794955538024286737840772031197910614867066545302477561816760997372711082208140873552881617386466250757840587153249839467030686176926445699792077112603321842272233274502045913523293922403070572362792414423172875718331756037144747981195866409044336327470854761076580059410711747696957449198144346841870255133629876685343948766588854471792064815283941473036521606610250224752490748022614751786962996659670523704465248783596446057707455574095621040929471120496831404435730077077028432700487644119996145319252035233867801216147361197036061957158572111009455636737085626701584045327538383856648049335711110075795192073281786898409185832410620948873623815659667071177734274279974109525320266782170421527957786441247522148620717936874288658104152774506728356535696453269326905774061160646656078860980028224053692773140711601094020285942366871888180351974167460683290009373167058531643042499811035401320535171898749658043957197850526462884294778317780301256764810194811595867776539059171649226688255954096208843522358265689936892622305947169769405111103616042633670005322913663407192866386823751241849901407616572481813255584063080858076270805627701541403658500031092652363132851454856504944638294312415697716550168466396264319000618127174792614502533765828212260541325874132529536108246562824909473910887187604825105381986336548989343349647449191504559535424883851945049521616126470906326042362854540139027406253257348725647665372620793911392870144263196107509625040452234536602418706891402942723463045036456613599897705713148307268302782399830597727444532103492327582069302733526328450713604085847617306140309989079473045374521333615609510046512615249623433090458840834807491188379089766127777260176618878440631118987804730628499451340545445662701629365322727967333324790009307549897962530290246397903967194827625011077848988700067987611225335098710895982761156293713892482363848082797631382225813816781446039494582459464418413029514752753833845483750116892023207307345336090001970833537971275357750049230663777441539491454767612568656012226344128401504836816658571274347440177287204518680070518517650092537992155317481839157301591934820301813414501869501450444354094670)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264594,2896553964591018391556215411051490582794835,24989711368122979023220606944547413,186104251986539797038821883895201075798,751328401830199965595201289394025873053751355124290142,43242750948432238402841872903017172,29858083935000943687662457752916740,289792231345834419250932274953537065733,265862476172014914599720371986606068496,297767842154862020708585894520412967698,212690516010896621932307325074059301653,265862395022569459364472591800288678680,2911758290802637286683556647705,1644360048722908113337516836491368159712026,22717804197572706780649241734026011,1408686132440504643367843137582360346667255744609496149407152174545348564882165826161587201317704597409974365557310782769074953884445,148459852574,37321971159045143031472553543996192,171958756401406623439559965915246765855022735061696742773518384860240183951524049239463301139427163944180932409151592875367174946,25962603507745050016945417319125796,149533594405,311059879228909325849004238567654429478,34887794776707811614253449079100202,41657524977320113908159717963498964063937754141486,32453915510862602248077773164221232,42594189297145527381072347183256370,212692057483966287548203083734434747188,60728577971631939707878150100545862369560184936444502574714213381645302814826974473687358184138357130941108949813,244591987919657472650655796081387279158,60728577971631939707878146618493968620812142660761705713149115898524359017911946305946577039423942151581676442423,6204287331346666654518686071043287980762753540412666549053,1045463088053689102007748755653322743419716,685879352870119953820046191224656377792988076494776857537881343210306226207111923391775044569518111853415063785411397,44542568424457712653901311507501895,196739374274643526250824648695112405834,206045106198739534249954757431967028044,41945152189828673927506035142103885,19310914114291507199118939268059984,200727545010068633427437175704557556563,676028851321021334016976431199620474341718141677160495870894269859244795764237620738921478005796882943213406787834709,305741587804222453912633502745214980952,200727545010068635050768679594824766297,24503042583965443603043527318377306,200727545178486508832921899181491557213,156866754083247740392089544685880349536,2674044785497858175912212894561,904031575804392245143645056591249485087655456158094179,24502874146735860711267074377716580,110356576607101797108096338200095887757124739273575,289791500574969112472738420707288552298,671103600546472024116242599293978804216362904965334031826321629541472528714541398276616008270607848145298686604317548,206045106109543777467506061348937241454,32453915510862602248077773164024688,25962752096817538833002882751959923,42837340469862738669863241236419449,43486615319706200879726026239841147,674797538627384006542393759303367268010589130521940167451441782048120565130619261771436095732003308986624307978408832,679722789401933316443928639315885219736224097930748348284935318723651280352056413097862879013863923441725136477197185,43812262964150707576747827131454338,45110337178784414483880451213759363,45110475893359959425771834543510405,45434994447018386152554990564086662,138791064455,138791326600,138792375177,138790015882,138790278027,138790802316,138793685901,41944676733798531495709248820712334,41944914447302065171209562179834767,139863954321,139865527186,42269195287456958222492404841288595,145239020436,145237840789,145237971862,145238627223,145238758296,145238889369,666178349771922714213906671174584570890448206859544134203907196508183365321363318086067911442075654033011749790258074,666178349771922714214707719281460852490727937556525850992828092865941813493104246950189224988747233690197858105529243,146312369052,146312434589,671103600546472024115441551187102522616083174268352315037400733183714080542800469412494694723936268488112578289046430,140937827231,140938351520,140939400097,42593713841115384949275560861864866,142011306915,142012093348,142013141925,142014452646,42918232394773811676058716882441127,143087670184,143085310889,143086883754,143085048747,143084983212,143087276973,43242988661935772078342186262139822,144159052719,144158790576,144158725041,144159577010,144160363443,147385390004,147386438581,147386045366,147384341433,148457952186,148459787195,148459918268,680954102095570643918511311212138426067353109085968676704387806534775510985674772065348261287657497398314235286623166,44867086978116139380684467528078271,149533660097,150607008706,150605435843,690804603644669263721581071237174329518623043903585038371374879885836941428549074718201827851378726308515892284199876,42269848960903835281478738002482117,127616597381139409817474135336864093126,127618544730145851462618919374583894983,44542112777886345611356556604085192,45191149885203199064922868645237705,44542132587345121000604190248211402,44866651141003547727387346268787659,43812183745658419133560577319637964,44461220852975272587126889360790477,146230333691189799949440516922312365006,19148456740462739700920832449975247,156866104848038585181989455003231327184,156864157617870763629943435240900662225,45435014256477161523720047385777106,44136959851301934857934275641283539,25963197756440607443559670334100436,4378033287599953340582005454491725573868967864463620181334078386056234121962543805504172456074162541257830307792102200277,26286993318058866233089087030531030,60728577971631939707747776316008561511290962136703505510841821921329739097871233317187896636239088602385939010519,37159692081219635016118158491751384,4700814522360816914288995351122489271578295023060015998412009906663191374060802823748123935558279081660577312737358615513,4700814522360816914288995351122488276931822203486731687647513613021511173148501229052689054630325295341583287670607549402,2931508511770125558515583161307,2931578632419250345192301827036,29857420399139886651724736125899741,32291636424574613711617968346076126,3169281252668908119266956415967,3169281252668872081673844429792,4437086614293784211702045217761,4437010451524426632295009489890,4437086614293820249297304687587,3644650234838872628229737812964,4417277155518394959670354580453,2674044787859293618926168249318,4516285764802221305012859180007,4516285765982939033117443494888,4516285765982939033116906623977,29856974740725743914825768683082730,2753282622960706511864854680555,2733473164185317259833700914156,2931567749578026538715247285229,2931509719957967308410813944814,3248480404358026903089242706927,3248480404358026903088705836016,3446574989898129970780940669937,3684259481425906158219732587506,3882383085170482968103345066995,4516285765982812925730270483444,4516285765982939033117445460981,4516266421989107470946063881206,215350837716757361802056450171237143543,3882421773158037992859834127352,4437086614293820240499064181753,4437086614293820249297305211898,4437086614293820249295157203963,3169281252668908119269104423932,3644650234838908665829293298685,3644650234838908665829292250110,2931567749577900431328611144703]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 56267410630536144199487443384326666921670971361337680020641578769672812088072222914596780758621434247554392042940258150326416502466685869844470621821439955325080457810083035205435832542678383417370765504479867680080461640018869371625952419963581174250600656143198462537367918334655489331121740514589754391357130341313237935465717442407318397311057470785629499943953192149262377474967484079407936409794930633332766692517947257451292503195689847177637473174359561237254491799587535298901667076568184395354473811639585431404090552466133871734508205657725576167466044909485516196250920157237272758289727808526457752331091203213313154113137569008288377062589364906215978546621047214435839583146629169602804594503702075211870799342976954360313004613993345595869837949795832815947282750045395955994548646845983732184701092588284850980947368022841399054744558810336286949731436330378489545157956262857393877969944125394705134984735168968741720616546685036489242527594741696372393717665848650951327750187677371582894039560237842292535930465377022308152558131958615209460049419792997051447734684182480900917086106537658866473445260386447290794471789537723491526129894283575200182120043069062923122448087170534393648463329993326822972245151407108139060241235503558162394245628743051702329081665777051386519306371460757507054465139893538923744999985385484983951216873535874466621407176433545681280516188568391423748502748697078252137431764793124536602728225464016754761155300912400974057709968333927722048466431627522984608478769411911427411208805878320140626683665986177133542269810781169632600355951826943269225434001009736814981970598156395591697840335211121927810427700222567544348571719560365360009378883452004718021980681177680351562840772547577044550362652846877004142928524280081818891318041527831702177768256337162689684060036375163246845374447941209205773380732061752453067015593631093662215231713660101223394768903677448522641760294836623391023801088588676596303189771908491918596243307516222516057324540089935003962607028782530923640250979929094604653158684263355397227482795850615770656685822067486605302450676220798792563765667776495531803628754024099638612892717244353475198492008599585127097858920741787703986943232979658680304418655126212432744693493381513917370218519411576985870291730156877237907462974942555305748387142674656117006046051801737039408456380449644358389876055888657566888180443995896472611715775842035832466819328719083702389704151014305100153711337020740291359011518011687593918940806975019371344214773894619506966769531301134453485598137465795115469533441453302307201282995951898549876230999118021754798709526931398979308806225499326637718631437863203904058466177469518824914248262450382659519383288706636365241402829370432441844744284756655882910643008869032055894780797671597598397208615800193236043461582311557980136331388348749771946564917058850584199769978565705666378004647373372519894745373822053025449385204373883476585719054032020849141582913968723304049771183671313370790814326717115663394915387336030687879989863107503012471040674687823024499234525326361921632407712069500296354437611897590738602555335676661514018966607634447019743392516000487406605940428665897134480991483405705751294308330096565744041091790799355159141552821163021569503839620003701671273514341989281563003899979289947075439796021501988857158578511604788883436444815198319669663794370335478780006253922816401319451380576777874233822727377050409896242035370627259540905907736991332559457747805630019620498567820743499555560155983683607348718209419267933703373363383797470032972807506526939306951800401655120016484248984280015094039543770473034839745952553699266475020051286104)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2931567749578026538715785073664,2931567749578026538715784156161,2931567748397308810611199841282,3248480404358026903089244673027,3248480403177309174984658392068,29856826167367962444069992995918853,24014927634359034497631122274653190,28559851265248772635984480359683079,25962603507745050016945417319617544,3644649025913053013600563106825,36348613611995264012428742509990922,24015492156778941549673108507726859,36348613544294680262278551577203724,24015403004544226530929624579445773,24015492193046716318264766279848974,171958756401418937468777087512520758115347247960773830546129515192649847355310092506029468213567374431272938186348562514639426578,4549711394572603867728902718383357571207631892,244591987909753951450929009756027917333,354244615838900883189965544579389297687,2896650335649181557428597256690425469670424,265862394982955378107340423002442961948,307070978079099702552187103387341755424,36347989618887365047954577283879970,477672408143860316889944025238354156635421260444983443842650899658587228017704,36347989610424589072672802137445418,5527941436435529781595289909910107469299529752007141764235284361621908986250650188817374283102090857394032039405648188460,354247131342993247830427383323773178926,265862395022569459069324686621476656176,265862395022569459364706811967606887473,1481023850745307100354381416260042961982514,29856974723800339718400574065513524,36997412993724048735567014506140726,34887794776707811614198458733532218,36997244631460116396829827500610619,305740289611161949215212099532488086589,3479275619725248328983523385117586881175983167,2504635087292160627064355110713220795864135,244591987919657472651178308204752180296,212690516020836410021178806148493481033,212690516020761455292052988652118086730,4437086614293784194105561027659,5538028350021806768268985469687038009219197514563092434281735193724591861192801324507496575462918599803967030644476843084,13470597561009150779875443102776468853170017357,110356576607101797108096338201424233487612941472847,5659071313057130608409106680874679190828402473601962286445672351062434718474840755505761201397925060652524991830699381841,2880193821469335973430541766318724724397138,204715715834671364975177894640386446419,37240900967143111301280301044536404,233962301564954213651349218352329397340,1377628525841276796679312010525527233008736,372204367015233805325378681560091399266,28559851377683448706725066174370915,334986226631124637632339372797094270052,45284896249742786430267034266150390488225698318421225148976937201943084131142819924246133731784700876725543274302459906987109,196734749390021057261558246488035038310,28559851265248772599960081387230312,334986226631124635565961729976810869865,11106778459664890910575025910906120530865951857,119642852593410636267825210153010730102,24015403015424558907461287151801463,204715715834672574343773432228915319928,2599417775696536220268377192238943586345498836151864235129,154188174323148101668610621911718310736983337323580528067789088705432326680413409265161343,24015403003335005581428613681812608,334986226631124635566015755579347965072,1355813235325100650345196425946160530461843,337644682622694467902191211262225814677,37159860451945310204367207345001624,11280538137644487117459915507465246349910508161107757503641,3451289536070018184063319315120656269868875923937977273557891171488925,1341090720299871455868478214488672755377476238050759839,233962301564954213651331188558778078368,36997581374121130480728698708563105,11106990825108841073412397607028477404172260516,5787373705115954696724124158258484712745684104637124973738,212690516010896621932289288684243522731,372204042546194121397460360335843202338,32453905642403350847595833979311395,372203474559489802933572223882201470246,233962301564917945434110979303439078695,24014927625896553688260121381279016,1377628525841276793050615946167392676877706,40891843652660117640549271938536844,265862476172013705378482625205320029620,305742966938750860027394045231904462262,3356854020686336587679777401099178276495055363167138391065165317019072,568963797815889576274540557755802343446864896900267904143345017415039355805873919976496360885428817073639,6154882267793176535007180240763900694642949338716180911592,29856974723799896564089489206973930,1481023850745019875295676635358312045745643,253903155390880393044860577660962051564,180786690887019922300633359198328100334,253903155390880392306648525745857992176,36997412994933269703086823031707121,24014927634359181999515117696554483,36997412994932236667391101305591284,52643552517370696105049249115493098590671933982934551048474138186422144442872282177640312104948096075815177251044902855081081363273599784369711962162323476355061247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 862783247152277769144070057569717053831824160279913839027834660217602615741443114120486281296930041100050618902786645537023207437785287532746966654386442744910035809494777683000471197263764593985428743078447960749128476499450861180493827626282384054586051024897449916746301244251952277027314800567552723033314955823985851758327451339601820623193858676313399392552188134487102373203799203432527418085469853350020466395176374888847339417113790392935401631337732739375854226157044292563719405321695190763056424451012763247600603425592819310375064432221328791402285337055625663575233076775342928473384149247922049976651090433756782384320920380799955005112299843802569379407643035934937924945714734968378730797645370682181780409361548148925209288859187782052876164510636723038847830612915213492212275130878361362595290505031639933678123177096932573129229004466978303010777565170838272546740452717656941863086383911869947500965829050790236112305698936784316483337437101458033774953947675163855896106532133047814435651058372640956250496425326974230731915436189465225837515396801217207926368247185503713515485720105839261453947366072563915757269977197321363162013457579351603007067193874847266521887260575511925888172463489121798299842864267095561505785979246822150824230698261062372754420885991249356325780872917313459690207936486008288419167881472920781078009091837446258113175477632166942655803683623775766116359795415380477377864076279417738105203598916416171831920886222051658616045367733059660068090415770841821501042981306873203448398976289998282960412242298948466321107004499189064978706578636163191593469692016195242221633866460283820268884632558243276301090064141763542368154310367844432964563301235609452878599300322670926276575878680805936945255807285556333749673086579699153474711333555611642494844476693272645016776427345261244125771879600100954909799830966171228159689629693203136886734957203584678879421370394970079754571117252713449218535275111444338818360152932636733194006902144304276492549380099710348027764069111647366897022945611499659969376253976050284898206013328276253183784675824979299707051085703851320326851688093929313800652486841833311025220036581923131819767204374032438894098542341880934174834865917326761334669658877639278229957918350213868574693529259992496276612691018226755918548662906215037111268345193189962463162730010044697572082378284145559279689204902039015334057231826050323401284960762387788058565881157864073398722450643790312581817642844748005326628174664374186550750105068047363149710373904088600309402050195478595443528989154563384817381710285735136665192509453233256440358198497758903268384393466677293101600178682245080359734459769857986410503093434308932013545443580361376775995581726877191857621867831280495478655914597162685487737447970009127120054842064395103667402042224887708639466739973714617490820796970841864941087662033435043438855800574687940871681110617566439255352661803070985461394875588104213052341561926865851369047548918881270666303681958786138911779430611299504590276192254014896602211933210769646346597875822223444075628160897802003473789051001585296300878287629251442216014162389161295440888990440991797914766610)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41216362206313673940457628393936474,37484250253795169763518807280129675,7171852665026073365665195712529478176565888393052274446602071262172814,353595011675925481313622101479824365199,40891873363221060201375107441661617,40891873363221060705815666282469043,34887794776707664004217072038155983,337644682622694467901488632115015620359,305741587804222453913786439643521488653,2931567749430452586125570873103,24015403004543931401038843735185168,24015403015424263777570506307540949,69453588600573953107259871565562574769143556454204523079433853121259085772711641391518092692222482428,9024219781817903061063661234384427292830304340137595901951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 114817603108877024273918894843919826076686026636657406326977884652459631631312689128908687346173138258506154193739276398210388872857903084011328629623590586387492463316024108243313235978231237895530595141578540458195923708315323670462631020484800264990132106481874472669032685094922548295634048424308004192958191729888373078157726893568561829629577288844864426536984172140390719723645107809737520123952738784061178449647939293008602967023561424103496016476310439689129761718483348022050049764124352083441708662059656244025644389766628779826605105543026604091442039598500291279213782443906458456816951279512653690638091768305578442730065813944812539991364579696499921551758785906425182666257654764695698032981422083184785165041173707527322033383551447529617537375308614778502460545372076981946148853926929883446178575327178710317698686816322646773704169813098984230000020723139119275232331826423281841932075501520375372290313704575940141209037831890899371466431761541265894541423622595169089907085967343676161290100548431179985159682501621553800787804532236604244341990001600660731699163517862084623246102156923295232341138246070282940405898543905781303053030118359212898618784116554040878838446870088008153230458360142037451490740528276388570008199311793987636124022224301522411863384932110208139523649418652883353958784316925323057178610957992442767188618675147281784060509034049585292116286762653530520842500513810688197053515241805460712089506028760500739924060924906079066355171973561305618956753559876646089040639805131583731735501588499067682952851482010882227512425784787865882064185508460801283166272230610612440700597069908987558453761645250570920590833299191870347241377895640442589879950392601542230210715372109888168985310845816503419973501104284931878809698027535833330630561899275860223201085110640667516248611137505756736400305423440196352411830559283431834511978008432337862418311770803959019623792218375280047887404365857746159682866399489769256227473787189825273336390446957672709046689795364555392960085191775723251007263549407585925480326895886818512975334374655011121907827888628431871325085259300873814500428034703291072129158061510395458498439672236156059951066832768923488462325422842650057332752701752012145836524460850575105569846474227413730245495778150350003613302254771371710601523434088414511315179063988593785418613092760592171384450840600811389456894832862225644385315166375771461355632984115097080778915881860274473332186804517918764621644559556183454679439827065802397089496719071314785741887628049046081516078992107681425993619112270149503397685700116839675370824681234145338179691676525333934248185923312169145295000877103776622289169607326643974534910592713057017166778666001379782084377759492036818081417414636940477581479936535753353287090056115393991327812202006133)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348613616830967308897256181635078,36348613616830967416983647238526984,45367528243378641045672967436129282196787010692984264439457893942862042644894381521850450227081528237601014653049354401716233,36348613544294680244259755021211658,45191318289781158529746954191280142,11539956796952614038469370832712902060311552312489632315678879956454287539094198831217018921897715187217264636031191853736498451032676368,37322139518890043049210806425491474,4516285765835455165716335204372,36997412993724048717539406822774805,2853011777545171869053897302618575758235670,2931567749430542671314674817047,2931530272730134617810258925594,2931567750906282192812317612059,36348613611995263976402144514283549,3248480403915305045320213469215,348928272010818129802198241841128773665,200727545178486508242608070025156171815,334986226591470657247502627236401027112,334985658634503496390561780943600490537,204715715527663444600999124053932513322,88431287059663199562113333663126607758584455469099,99064256556,19148842992262549350840910433327151,2814859607507293618933214021940750292457520,446096283949101959950211123,36429713539850698912568583945590838,26611551472501694385977413647636536,1030085803425866628615685380155,11683460271360928952060639893887038,37484091780545179634014868556159039,52093929536524157818948,138253991962742876746046859520825104454,171958756401418937919807378216421686831305924486228431931846675267546861382752193172328822679256729383370555211089523209438074951,19148843016445345784024781799430218,86177519691,11539956796951126501104641972487651351799448974986153095806031134505245281692420110663410073147336879571590722261890873652971687850907724,37321971153000070040366024809945166,354245183993966258135752028319805184080,29856974723800044570495402229897297,20528264743312024857154649294215251,28559851264039846780347651235780693,233962301555014424824607943530302183511,289791500574969112473386972039515609176,289791500535351403996074101564446775386,9024387452232821558911250618473614195940164889310489745503,79197345892,7258713083013303670230472422430194903333420135508447860839,128983942544662694295178733459481759675131256477804,180791640716103037802978328794078910574,3971604240612295381216374364272,615378959296248039395661939,269408099157023010857464874322448136472502234062624885,2765985240045132897769147393483157471631478,3836087548218650282393803440915119821295818872,285803329829580036330057194135986018426,269415772397458143863466829732639541073837354066745468,334986226591504509679803576414528870527,334986226631124635565997741180838484098,186104251986539796595883853344057596036,36348583901434321181318742463748230,25962752096817538851017280993007752,200727545634048443732645679314963470474,353584951521513355536728045205090015374,305741587685376582922209231596652206223,25962752096817538850997489246410897,206045106109543777319787973784808134803,2824648595313297358520123523674199400419266740110621494702347979367604252998690471552716802072242189722304108033160091798,24015403000916416018380011912566935,3169205089899388377286107469977,24014917728420868575359661779753114,198364101591735243564286210386396240728745591795641782816129973097256944556322137484526076389524261109333540771477190027101280735557098510495,354244615769565360657607717522465986721,2824648595313297358520123523674199400419266740110621494702347979367604253364065880885442531623163397901410891744162191522,24016086405474498940258565040117924,24015403015424706445376282910922917,2824648595313297358520123523674199400419266740110621494702347979367604253364065880891424057604189473962474158624149182630,204317183291600500777199183033228347795729573201381479946988444276600421829082771768424181106831416187950336116241990910246941258438743791784,24014927634359181999515119844038826,305742967166545125882749791263095396524,244591987919657472651088141645614848173,16415090826825700055800632573809323406120720558,25962752021862366931282223063636144,212690516020836410021160769758677702833,344805736732580243959976016073510668996492521986159850427532712325147003584480698351003913281761410359776638482356405,115376563406560031228926615298328434077117571335305962938202905296810136879713883344314545809475285687158938449288637927751002502261087770808,196739779833647096794409754901029820602,24014927625896258540359344638302396,25963197680277837977869680838187198,269408099157033899893044085076450046244453651451058368,2824648595313297358520123523674199400419266740110621494702347979367604253364065880884777917625270939964922959417003055299,334985658634516796935760820683008645317,305741506674584039602324779197553580231,32453885800303577860326058170489035,2824648595313297358520123523674199400419266740110621494702347979367604253364065880878131453038654973978161925072588216524,573829897749123158482543377822569369742654077574063926714784376589539938128479153937095792247549697142985148300630221,29856974740725743986867969826724046,350936555684355638941192705867319154896,25962742176372263093350481607530705,334986226631124637632339366196803279058,29856964820279139559226904380086483,29856974740725743986942745207380180,36348613611995264102518327780743381,24015403004542750683297541253535959,24014927634358739277657348667316440,24014927634359919941346655232825561,354245183993957794326849152608494524635,180789044280397931634582743388680100061,24502874167286566609022247913330911,289791906767859638938543304787067803873,24014897915335315691232747059419363,24014917721167018437698118224189668,25962742176372263093370273354127589,212690516020836410021178788556307437798,212690516010915964745421141548668557543,37321971167507476194809173950994667,36997412994933269685059215350307052,2341309521597240974910751986740209737210094,351586159847331051444157930458828609775,353583896776796470836774495817057769713,289791500574969112473224703885473126643,23139521292806531960996851905939041488234633134986211284601634646979414040565272343052420158268223797799027868781280271374582,305742966938749651101484358611524524281,2824648595313297358520123523674199400419266740110621494702347979367604252998690471552717613408251298116625630120504301819,23139521292806531960996851905939041488234633134986211284601634646979414013626143279053516811602648489948656799152035780991228,359053624936848659371366655,41468604950067456088324,233962301564917944991317048532981881094,2703702151933648721566110947591,24015403004542750683273349849848072,8018640125299105894167704511987713694682373720618926033747259239917107670200533421607666425483017079562017035,965399437467234187208298948676678658812903940072015232771369864848898579812800999542565615154963387881743,3238212052350653812332205630263897176579445064891991908503468277446156111050392589664826269505078089418569508440743450900,370973870077892906436747544704749048947677149938109105031860724177250192612754914686141129558792311041463035563414662597476194586,244588337076025294740818795960720693531,25962752021862366931282220647487773,233962302485981605241017516099589642526,29856964820279730161315023364266272,233962301555033768375591571344690518305,233962301555033768375573552548134525218,233962301555033768375573541551139199267,29856964820279139865504664390113574,29856964820280025435358374872520999,312791456391284432074672837378029080612514930059805752810150319536633588929735745758234935073381042783243750556670262,196739779833645886687998519554443843906,244591987909753951450929009756027132235,23139521292806531960996851905939041488234633134986211284601634646979414043560985413390752097814667226761932240648627474766157,2824648595313297358520123523674199400419266740110621494702347979367604252999002692887825063639345787275266676804745795945,2931567749135250637747737106812,40891843652660117082052339804412309,38182550829014212899740336593997690504457388923293094067487720883513055652790539357035592298392028008557100243394,233962301555033768375699659921885272516,344805736732580243959976016073510668996492521986159850427532712325147003450676227158846618771572558539400736917264838,2824648595313297358520123523674199400419266740110621494702347979367604252998690471552052188074349731785942276495567329735,171958921685603433096504333356398020646181638983613837284856336779646350976433755262989105574729439381104233626526969387506833919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 177979586293235309217799170512299551894620512137731791119281859736322781746379660425094346319814596928947094862773678335833797037617102600360794058652215202252240949287517724126601809175247584283802464475603730410328664720881711253694477873073815894671680096414216094762838275368923001064767244674844379859073407691797442552299030322306806961104358688883212978875519411186820163493706114001327925899562582954140360892539702304265900392774178199490621310954143396929682832754253047906215551818614631613238772461144607380863825929220702001664691532835673684316567991886836170160875083344004890556039117960167785684511213561997076902589921997451650541534953815032063288898065794358091256237648935212921187736234220077917580339047711046466069323107206054550391334837662457236675285531735362296484837639130652577032413848569329395207528508594053549162126387891657906123753414786670849596602952700364863509459070357969975434508779649014832820664797271920245613708198949033108176098917059010159052733579875317268199711313214191105943909538752260842943021503866752987659762034932039867256731837458317336811060184794699602429003198843417276898486514443673645112012794606941809236934120877302593352463828414664446235174298537112106379629292300988368247342523214065167251595962559606820831999944500793983608264424544870401662905370829726160504799484326951920141450860090600624882487577366603781338980873599127288771022701608600787647707242745029126990868011079018566087637759982927687011815795907983042336886480980053123014184488017253015874582781490760067486348136264227482550278749742362180774057485475206021673006803119945673061806683804947571548668706468806277089698342008715849650720622314751328658475299457318044579447207133053228460675547993167831059348881462348846928037848039710709464840774387297389304754172217562382843564499709231024398822133527954598148740829717414270446338637631487400385989714239408172141882642144428928416093475988485509920451481616163944277222715527138415329543159182011182270285999789739445280346237501660904945844809246952057291901479139862335714355998635725975070466912219365331126652271209277025116755286271921263780836188192802659644064969215444786799085589482571206915659013481778637507406634605443334029980871714676877679855481699109119779258966182279279066052805175891991673228032107965934375362474199246100096748789655106962524906003909746690379712924810701661089426630384548568922924295494913538665432325482621534833253466682598166859134440373431388463008707056211567213487530941769133795760528295729244722572565525002317408582292799365746521546959331081861167132536468932552905921673251651423880621260773586737329192630091215121172089267942184369439048921818783478306121401097428020978060421015675737072779341765527344282843934745980646910186814731345242972790782821602195718992683284701282446719528499468400747557183056220975630874033572443359815264686672693426819524005292363170648662820045363677338873132781791863112719537652150072996781305225386545586680110380825846040319308174676050300506130483944543625672073417094383997695795509144910985051337250691810705836265090382350711555876733084445300431130463231706864803304501181718329172125469786940635436484450607363178641574818804729080897024946906836276054153930988639126380859571411634041095110062921519439197713472189821404186181441425938886762583565045966804689621270866895316139194808307389030218616133911285257650948228222732603280)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [206045106109574001498440136028421134885,233962301564954213651421278132237015782,29857420400348812579478538015906535,13070007970606138236865124198943010155658872549020031621864,334985658654325046490164494525854915305,334986226591490000208748862462601468650,334986226591490000208748882253810768619,20991059131031081522438136070402795420631014659797467401074331840163147757802760435670368878097097692460662210578917384887021,23139521292806531960996851905939041488234633134986211284601634646979414043558427696213545219057023886295924974299666301688558,200391847885492317868682334377870972297637007658340480901338790077501476746278933821347709588421578353867948735958493883214699248,233962301564954213651331188547771996913,37484250236870208162690051349093106,23853846944154740722340333189536500,196739779358268448826455222215275453173,233962301555033768375663628940072196854,36348613544294975410161736666749688,233962301564954213651349202946281675516,24014927624687332720740317417151230,110356576607101798486824804139141376371162039458561,904041075565377933208449875214025093337189220350171908,116933333969600480352173641170382078465030152788741,29856974723800044570442618959862534,233962301564917944991317063940371913480,27748455833809861944499745350949642,25962603507745050016945417319389963,119857585710319015125355296985217002404918193134348,14274088619335996136739944808491782799710493455,16415090826825781324099216635502869290706049812,244591987919657472651088113057506958101,265862394982954168886372903193915431702,30994037522090575153807239197203224,265862475835275876673440246468148992794,24015403025097441221909818387503900,212690516010915964745421159140854602547,354244615838900884223001227105633671988,334985658634503496242735626774791330616,69453588600573953107489614831295653448009664070174633896731732044875880210787184980317783488024648535,16415090826825700055800632573953440793757129562,2003795266946496588838275863450103894023008,25962762000337853134059480454011745,351586728002387962581041538487933836131,108524213413721979672592350405842613943800015461228,2941499083746621057438617541522,24544265226485810233769671935508679947869993086285308875581513336937526349938147023269279834775319376350213381488111484246945,2996158140860997623711959953069091509208447898336236505434919825140648216877855892532621686866803968317709395788742892452,3061200655156341463227930959539624819037544177202822880906882861096062219143631017197909848492112234127743460653022885627734586923943,5568342037677457761719977579212754934166882107739656251913772025540846177928728616156929170390136556834658505597820967852,305741587804222453913786512211288923055,83125069011206895827265674792395877354929721859015454648816835562017653072086220212454675724094714858377268272050,36348613616830967290882857672154036,3049095516132774056459739129932759820213173,359057019408000589192338360,25077583125955667173581695850511712978676046407959680633765313014218726938333385175571087690526555858700188059663506504470273497468345322,3061330627601459473107358184309303784349691770578055835132262755961526202958134986526496755947381463940840250929930948175795075521535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 50757033956727948594016635847760038534230408261589020751141258289491031212794023811549853694857278682062954951625099541683929986274719949874144029674855585310010569991942770382941045727025352052200710486716568225205989149237485053608310982435611104917206987585346168165263061834380927803973819932372479981147081321718899213372762210091936823127954285301968226067017294399819139489731972250393437814209261921333360234642527780684875065253102869715569543105175287304217450596437927381297474389481241356890578788242281552583904601459024360249051040373737836979829786624901655397968343471812529979327366057820922264858535984365201504388270452174430553570634450842534831103202124512805918440601476475471103961749046605662029584469310004800280837846969076250995773631976443591785280872436560351637827383959492856109579115421464975724539357090510542313170785860581842986159059431686142320363004483388760193576264786140424149842340290588060858989820328164921746700498726638385480319803187716693179632462107183450192360236036886122562239285313613478662852524136571800782090148811566638613467779834360530879801003984363673362608946631947084394405085051907535293619655543849198696364647167180389058961171901432467299389230404834049735314517552782752701790917545423092282941387383167517314498113633070597545655442829189538967707028403079138349955924597212603412699659679437882308071419118544634426717431461004446582052119055104547536408488168215432173771923523366408452982793434352554921190107062760790642195400434748318732656855723709153486247008461965162004547799979083414645797771417162838672427247412928168616402146968194410585565870943536875026826856278831729824142415365053790082213346014810822157980329378320079135185909087767809165602482863146185730738489992113621131047234007601614538214292055907001535658681619313517560284714131032902905192472927989638745037121345983651902774449411952836448970788310981949979012012780696813501633067044697316261291163784931379747527329999181291988502426420880507401044883851443703947460670497987670826894093399689311258141859090229285548047586541272337341805787692964540856303321181343730105928061593787794037566574256950623126838238316622154131932365758327879653656205551674418548447762445854180657620991956945875849541734599744865759704716485065581686836581114276951700404409080293521594066150929032556510822647508821065108571942752271118448351491628663174939553936979193999664584274100635975354976649904017292236519749893573574008996581270783457293132975294978580107870444144129737690245764307323359198552298107211576761700037346691741137334262671730076224815327755523758593748361327762178337627510613803266015838556863989079848174884827990699089384757223260290488384290967962868800389114577604985855557311591687945695553407651543338362893600764442791790813587103392444479229887824308138308447080750470630028064757875952279982362199443869650067552070573908120216665546170125746689461286835009213607224481646702139624083301982123072184305)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5568289090780637728308663646972654529835931405020098381623263414067856605344663332483462491747093011010218026467722370053,36997581374121425610610668426501137,4516285764802221304996750859349,344805736732580243959976016073510668996492521986159850427532712325147003539879207953131370614544644993385760951475334,233962301564954213651421278147269631145,44645758369276766894758860017160662042723626909575329452158070084672557609480698742892668795222270121117390839188,4516285765982884989921915051416,199140794345482287699605245233434311203093951683995,186104251986542214447360937618095447452,359054658098656165780102560,341192885534001089661325840226011502872561363895119277362322070310820191523427730199472869729182939201388537627091540455765155325,29858014610358743508083326075837951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1823478993402049390383425466552837824876700764202521029227415857500505595798984057682981949554801706442989448300784760789512626005490609584626853449507285178409329900797597649419402790325534595319672045668827863650258774870907346898734994576566880681126916923715333250895721600661980850452513611816158200056544111716217079540045868929028228650784450420976675491332394357030139049606626069367748558677388964512281334994533443171883982663111174289414069469497990071025608930813405451103987718193788537450449684324422489653117787587597949048748933160956540824569925762188984320489414473515633943059215815617838982301679070466097103226968766958591149059096350590333839801363892706433288028456931520728668439523309493641061726179521335677652825068266999808123150716049556782446424801377339522475599628872122368107988726338486638798652447884773506049819440138819523099034879980305554025449635404046968363431353718517691145436061052819582097015032847695080341108115698909688721509655225801952489327818148293776682320957243288571734217841207356439786778188013327700445184517946491728866497699623952886017760806215718958474389624089363924215204079346597376993283891925662724659837770413408911408695824157149234500592672193177911769824091975638994868100387155854739782188628788922917981292256295603420817833668569443504488237234699419298576233250464793054216149352484446795590045087981771625901765364513972555797698032996766915666820904042277125292537921160748139243587846387730192475319640208411852829224090455324588611579058501234592939052373504508372983818299800548337572960332948922014940301178209381441279633442490511737200466301799299306473711038099878899790462217039642294915647381429491112355856089665704444761282134743093892545016522054683836968160332579728914429075717741490463026800326646265097712231511767367546039667522382820006558924004952698044348585738551844069014753975333003371421366573166611586451088983031434929129151969332455411728537036213533010715939092014507358043472395073654716844457153231136855040376963746372941216927807125667011918712675330062663237291166137438034201911401591800994748509317331088997691553927400127438468537861291478949790859950506168275224461068175797210986870475570800396574173123257604170208283047822553604714061059141967381454568290909766605431656532426234695407536612173897889554178665555254076337334377259392575850269089802992549949628130826966367325218025342505460111916324891756381208484511587568183217738747989830521538556112189878657919271386051279089895462643352687540196792361673553056469603067467472544260957157681529147721474210089848560849394107109021991660016932371784880818958559640944047048262484886138061702042867479683990687074472656063938082407526050402806203423598976380668060573728319750672450731721074195001300054705686380822679095736938145092493428)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5449921675937105333832868654438557378262161487982457468849241734664782206591544793657975675846223117091446481,4640293040843154980780466292421096729112886177734030123266315595250213439271978930645194616551432970992284598096174882514,2177945404801314537828400712023808433200852,877146333777121417525396601715293208506673229153810952042366377688,4536115777825355249546074103513,54455112777958980427482,27422946905149826026989546490666715,484814970777868088527396573,1426203646406363384273394835166,21905774902143333542426947486850783,21905774882800077508576728058011360,23853123972658047252902510973787873,4437086614293694133112160034530,24016086405474351366305971874012899,3169281252668745956693143199460,2931508511770089520916028694245,23853846944154740722340325673246438,2824648595313297358520123523674199400419266740110621494702347979367604253364065880885442531623163397901410896144893058791,2824648595313297358520123523674199400419266740110621494702347979367604253364065880885442531623163397901374862947143229160,2824648595313297358520123523674199400419266740110621494702347979367604253364065880885442531623157352534407026852887633641,2824648595313297358520123523674199400419266740110621494702347979367604249710222475679722620336568441034489404320905273066,2824648595313297358520123523674199400419266740110621494702347979367604253364065880883448689629486024092055181153741676267,5387812481848380719962680139500,5476886125610784634690838175469,32453905642403350847595833983246063,5546266388730122256313482354416,5348166961139943741889718918897,5427395123654208079483262869234,5437269626206829298261298421491,5159816296010221388152397012724,22068687852418981315028874801880821,40891843652658051298917663467380470,20991059131032585195288986598684287943274648985135306632251579167451085211158503220151468789202996593048185485133402450534135,305742966998171982208312261200453181176,29856974740725743968868964479966969,29856974740725743986867969558224634,2931508511032147689380639907579,24015403025097441167866622859058941,29856964820279730161315023095766783,2824648595313297358520123523674199400419266740110621494702347979367604252267939652887265992047132052545120728714527743744,344805736732580243959976016073510668996492521986159850427532712325147003584480698350273746536029950260543334455025409,15577564092362419610404890259660546,17850382530662817376640688100876035,15577801776853504394489991856004868,35374988619123491063346348387081989,2003795266946496588842850655980383863054086,1742442458415038590910637794005344580050695,2003795266946496588841817638312256127672072,24461895493834511458579386520736202673051392536418515735026707773132504485629752663738734080617868451399896085917037219651337,45284896249742786430267034265716436639120685118818303947681286181578055329903231124214195368740338518805476235937404474728202,14274088619335996136739946431877354068587585291,163707363317855402327695093332853109212567240613644,110356576607101798487359603907814437536325272084237,978837905920301012471643602360089324481633813055423129980769799454681331039881965214850880114593030577936,330041766593454182076882705,43812263020971992040116267060928274,15745110173908939150254142969809128699843419923,6669938462343471475432667843990904493600036108279608352532,875470296023690596394677211002133566475328172980013970532478328597,4640293040843154980780466292469988575087942692695377563415245529125472468487343713885591601225067451474166371737359458070,206045106198705684326987515821158080291,212690516010896621932307325074059075364,5449921675937105333832868654379271828572655595925589124524793525843907974442736824869773392834171594715799340,1617136797513722120375236280231242420723509,44645758369276766894758860015946397641540840740409703025256425099227999045053327873460634213845229475788427992890,1053717844979177208324426795761812552790788022872186683,24544265226485810233769671935508679947869993086285308875581513336937526349938878086309280393765702718670791047279208925601605,25962752096817538832985289760186194,889048991724709349664006518457084469592475979370536803,44645758369276766894758860018617663711892923712741888014930627470355700965687039590584996043836528080904754667370,24097721151238840560390482420572012,44645758369276766894758860015946397641540840915655938982591164096531736595544506812133646750227390504137442566002,1647139111154725884842939413683961231945604049898836700044413450542758476543810697047272439679032268035892187926526652063550571388820,374362029824018140435877675188866378413026790117771926815627598989598654465294800315057074920240291046490551120206356315537252258,1647139111154725884842939780650461212201516509629663395913212926012951512041216296156944572449261889593188392883965863448178243772365,41649522162375018120998980317807664149629970189717860161991382551059101833562898023065433685997063035705192085891933400047574,343900570802341006708530691862448551486905710781712864060259110739841402307850498653936798597923357778701988052010478379118731235,926925416066472221841793709863925143378364353978725774649611004373993782551332143373598362935961463759979248547180406967028328136787459924385646279980589055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 128022530856638549504084318642198439614066578489800076524622975411809250437664953101492101455995318516145897764274752901086881584436916776826073319856205791512896019844200315908226975554502564668276557500935705609192548297593316676577528594588929557432553259460463713853613168603823158988085876397816267761960794743572817064037272448503956873951609022837378378686995767355146257757035628690165504627070465116214952970467190654575479353366085102557009281403956928689563198341618288876455298121127873704346887897716196381608668278535376613315736918246668217009283489877373462590852684562485182619974005089504565002479461873533337728471226154046656300814475738289988498126391329620856861999253368707892132787509830730424226615847742905201815901988924205252973869893024113816267796638233766834046418304913213902181008718027008491038928583867887131222916761326910022592157801534822667825930342195245588665685859865700138934753919772170357467296109838715645749249281294683640432154109701766327170828436146606393313314715173781051441698110114733556558596465280230490443965949081514230453927775631188105910355156011593530974262114245770492271162888294135444431179379150189664256578607180209359468531686199015953801622174240450229696413769302181851640874875496857993648890898710614340944665539803085536230744152073729840406872211295593888530888819976853955048295123562205928229611451384966355540633829207942087938745513201766745181950596519619554361497759587095041178601073015302869745727326046527152830505113266303403148577956783818340604242027605278217798855259046676523240225935196596002377742041543575372702776565219659191353585193476367116148472155172331839902914086694935852327859862836682355505758020362346953793879906651208149314465282807740979470833087336624014871974783871529533877186709983247124156624798166610277723971454500499922133069586137054266222261723623818676708276422524079908574582422616692328487802032446907714745507976263080355970054934314690888524214876736211359705986695453937912113985312113533716517853074462205322314235525850295445970086751433757794705972869310306427976462617734894400696594064178811101625543390133051633035221533447339968150279553684800362595420477970247861930301773533135664399703452203466514724723257243764545501507750237909465173228966369558980720628123085961735808295278236714039507405043708077335787756704323460647902647752466599419169885817163814420807382778972839457873199479023995299839773816430900124850249865323733682101114321443172582236173096362932567857547043358324479419684660486673983820417941702397781184091980104330208575512463362279269529512944902228105997054160842775389854844491621206106085066435029105590158311083433558725553474923222408314725804972898648674781135093848942515162988046046514698663366143350033995633581078928226490555445828756745400669067030884061178524562722261375875908906526379890730161090114337578498201970081711488223486836919559914666274725048221110554233783873684050377988543104439375540799024416449250287131183901198017051134467907376846386014286582445511766463488052471596848446400819628840)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5449921675937105333832868654290331743352153410694543826325247204495605352179361312666210226278181754172973334,3169280043742926342063968493848,2373971973440353332822661843203198518173978,27586176845448406481615040281190683,665273642082166178446395099400675261639667164391423806924468652892529950217207191487574490501475825983775,388070205934956382462779682,5279133646005376947520297607539,4660955911744899035612835089075546573299729764906735382715661853994033624863940786444304913305779493243298164,25962752021863399894898354881601913,180786691213895330479694563797010489730,1481023850745346749501718801246537436635525,8458991859569199636644562134741961726270415750303050962536291665521345859133397626894550493760152297348899214,4660951431707867741035386623489893415787026220902781203560569231649560593215120928414006156572095195228774799,8458991859569199636644562134741961726270240504067093627797294362229766727079164485037550451617588062353203600,4660951431707867741037375552362983679786207952774741427115600396719308549531516768460559869669404860318065041,204715715824799277322554703946155958674,10385623761770341198625959405953428,567679647218447465356431800780599647130882513130257260955237385970886843433577650224359111871753568722607952866943391,8458991859569199636644563834673585965488677376521129890240212168282296475596415452337639233445586462056751573,244591987919657472651088220817162936790,568963797815901823854672867865088612697566679612869308931489411759707959316870992183108336889997903897047,20561984040458467506681897055743414843471929821,212690516020814649356227553649929003488,37403269200824208043363999530623458,212690516020814654078954333288272798187,69296061313590883423392270914296089549107924949188934379206391599019282918938368320463770661270092949315280544247,8458991859569199636644562134741961726270240504067093627797294362229766727079164485048431374542151454241694200,44706472274588392446721052128096511156958606010019983220173245147587636853658070176025261016641812952753423441024331043414521,189558958430671109824486210813452627871618114641807042843456591028055359844830639687381416882352465277537033521768875437787816442,92607063321957809381085360476622198889085038148622729460851199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19747886206783043577242667660343350241475770428369930763155532026175604966173074007288725773195964080817495093445507176303432765615913099231700838534291843190916145530436928696206443275454583875314289785476835909180509812398701814738476227310205813802239608795815821118798525594513511758052383155475091472534252372140821779452278211840901709837448059811386209489302732249292451174241853404932631971131420220387729682651571056220181951362660547119564965211465998076372826700773759186579555478322179486754088054099883310942638022105669661978582110530747659535498908555302386755270128888877369734892643906355488196182778366426411130148572199171974780963369171889858842377854080598423934308304661601539202373437794454642533888465965867602332657304294944438453158858005539545832908311289585579317526650472481391249293189437226457014897246475599431734613997094979885153082954549559976618802735434603450221226414489593055545163977481516530762702329013042011631712663784683663435353661977951339963464601081716526767403291132535022950733575538917079374973460332024058368285280304257178359113922200322980995696132200893457820639149838626563438347026593290110815079370841513862289696914492616144807461818345841243363435696949449829175588654070365261189378675892142614725183345577679974467294678882247167837289194069878215665584173347427921662334651533894335725396196828810926669159315128882955880279984657639889641638162966080570365777841635110359499272181384570450087009002514221705788241363797988748138600876254075097727810908733065235939939451068039468797354152425091442316721468695341215109140615197128835331834929396352980887629665626753188638553937180275241979085439571876668433759091361044375880837692865229515022411729218218622752231277842471814822801906607331392884709083981607852287191543642668250614039913944500461491769987971701080044293528764208470536408729756435488399725964083290623969215558440356036414094524853620514384377283589615644675226046760765547883832194734582797736326592356871510387790546165508682393791043469570342462586201888470601953722418076766243862107402351806756662992554910683913460625528859425518635498872134477935181104066076280766466037241331612153235206397938718707611936797918267297629491526959830543722854566293034546617359664434298200615672727632840284408708695311708897686046022249584238456894939064175352241904142551354522163622167845678836476324744306463170612765516144713039618920649163010125060595346415161282907057756912303613625309534074806687331331968798767947435133533840031303307239927337581195112838155909749859636711400447177196642980163733292703163981334301503224230524216257744849777895916179593811298544233992199477069139758313300726377396255520347525494743567758410937952382731388193710464737353397924469019729106222676079527553297904277289707940324524658469241792435941229481835808456103227005455593160)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4660951431707867741035386623697404600386540167209695845327217671977838597012319131661915199231933963980349967,4660951431707867741041355231124084949275065187070975270714685449921282762397137121996590189803268600003404304,4660955911744899035612835089120010735566859183949386640958998010609689298975546763035456625564818135025033745,4660951431707867741041354866577228148037987939815481251457616184110690709926466208556788136639780545728979474,4660955911744899035612835088779107064386853315050348892868387583634723894669430107719329686186844914945466899,568964344695422250531621919836824560012626620008326211869520695955740894420525864240448320666206786920980,4660951431707867741035386259239476123462825423503673674150774236198278270938960693699179330527541719252181525,4660951431707867741035386259417344533217586423782154143755198572116119158661754912552987231681354726815932950,566442021587299189529045808142074641060471901195557357977011862106234650772672401017283510003043634758459657981895191,4640293040843154980780466292469988576484332302524325752081629552040489283456866184746766630119799481143586754244829618712,4660951431708134751644552444025588682765192698416709548383941510036878254828948557104373541088907952568508953,568963797815901823854672867865088612643633622242109459693818141832208239165556841451102123288883894526490,568963797815901823854672867866898195470084204448451641721866102421705727838232295653671513125146924786203,4640293040843154980780466292469985592544913843804472819788140671115448680719961400660461987335938122186604679044576420380,4640293040843154980780466292469988576848582719816649952879028659569899078452317467069042790354514307969631307720806212125,568963797815942567064094467692059772349906967884202016197669001603447234793335377669352201418479560139294,568963797815942570048033886150779625282200456765127056800405906387533539436119239028309183493679813337631,4660951431707867741031407430514586302109448480839706066635634750831414416993790765614652449585447441413546528,4660951431707934502859934494410482694888909086464206757181839421772757723290449012699103067733751182114529825,4035078225666535759921336570110133535456281411564927901029970264560014747905617110974963912361109445028032221549028287010,4640293040843154980780466292441470073179899914608891713241297365315178520940994359560136824063552969772944593834238648867,38013280590587125602553579867914117900055981539474068802880481299520196601153765422075174709648405919418182376969514160071204,492563259969059541006022554974956552867301350576864741583088653838068943121885061158305952733825680464301405369377317,566442021623999652889410941780634840933436845613530282082489643929340828141556944413951694447080225227342611757507110,4640293041143805156470054435066964099889301132011753406656547280725900554585830404349739085886808714010111403451540939303,4599945386498047025108113586667706170353020736440103949893921121113112972245829721588272368638856953366373555319678804520,76360477407054610804178405997418185543680834727412194724251468881126519962807606754443302532256649652360271995433,4599945386498047025108113586675856801238998658195312224317314931048586645916421736298493645738966303022318575826155708970,492563259969059541006022554974956552867301350576864733354762324647129023854834621410667251046389781156174274670731819,38182550829014212899740331122227825595621539044945775892901916587349500063401108159047139662951691940765659931180,38182514128553313291812771994785738238721058175767546781213546639660095899639207424796570140677350274407937974829,22478465324016283362044936597906270448406835565696239437964486800309141160505746749705843792764068244032884051545124751122990,67492380614500616535667727262727332645034266745332427287053514861439225232712846374458675598378902062677635473967,4640293041143805156470054435091408531969565382339298955714858926187927970305272921679648931513776116433315997401718301232,4035078225666535759921335735727968947487135979440837703362189504526925422662523916147222199137094300046454727269941355057,4640293040843154978540721550292184366594682453658475842088549085276424372715204434707147719369949051610457609012512924210,4640293040843154980780466292469988079161095892737683596699381405219649183000715387399049189655822587984089741711454085683,4660466868015708958616642645365018174570936030490232311326056816847240279671824271968095019224266828092939746162461745716,45284896249742786430273754320695988604362056605947099876166051154158971994051757943667824550041808632852750214740401201455669,5497680695676698848439658205049107644882613705845839940056740285490325052065685492037773058180134251964893311088074007094,4640293040843154980780466292469988576787874316934595919401276943080415670324657469070761976780516019105855489764703183415,4035078225666535759921336770358918153041601636098212935313549336344674042762126605008754305307329440484109356643253330488,4599945386498047025108113586679924904766247575805057435949940808568836181917044116496929047969787575635452211085162160697,1032591779732568315020088151213618374788847717781627640111974409451875821176655820927435357863475104817741,180786691213895330036846605238414877268,1481004571746467187767210688394810408149590,13202983128245516506623520665225158532456882776,4437010450491282843585693622873,2902234423838578786295684908552753237828189,1595471651057511637145781069908116348316134054427730526,24015403004543193477223899436589665,343610791872621557239770770623390917222,360820050377098394852156813496118686702042572666729306885969123717386216992004292673004836009390383553572184003515726920388026983,116933333969616434252208668891460359412122296525417,5279133648366686291943709844076,886073739766463936135585282934099888884527057478984302,5538028350021806774994508275710381900200587847160577639444221509501102433168457515156904329298386887085648795376520634991,343610791872621556206735088097146544758,4516285765835365080527230214779,29856974723800044570458016686973564,244588336937369965121498335066463707773,21905774902142890748511584419684990,189558958430671109824486210813452627871618114641807042843456591028055359844830639687782830295926016494084676450676545944895464063,204323815711597072263315110512523185765921878230276023130108996961435541179242212509503203300173482275023991099734246922287146032452427948673,334986226591506929302600382357087986315,4650379954429431947300285125754453889691537881584098432941795578393336486908205891076932810744986639195177252454523839135,670530014115197424354430248355126553001382871613121184,20561984046439993487714018483810546614733480609,28559851380101300345947727454020258,4650379954429431947300285125754453889691545292277699152795187929859064150874355951569279182624068602203634451375424905923,4599945386498047025108113586667702687390434243694390614071939348014848245883520733047602604384147823780495273973147345604,567673334280936518371561371825669740363883826899485642797691020171275858133761000023250149717860483386403763509109450,1530005232583052626827539876662878144668365,38095912586685906512283945320770879821232609347374968170937329642677963038166271165036518307208817087626200415119480518189811,189558958430671109824486210813452627871618114641807042843456591028055359844830639687381416886340473872591629800773791084355625768,2556573416735792710849577615852330754168533468353867456930068164023535529367146143306560166524902390647735293593834335916083755721526,1032591779732568315020088151213618374788847717781627640111974409397429311699826930432157163187392330441706,960866084763298995719095220484887620528316991672525806,8458991859569199636644562134741961726270240504067093627797294361783740921444982303231914309468589551423431665,20943449429899613887279734718633633422287522228201630325574682720398258820551832736873875305459930570014910381781323572720338970989405183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 142436973475569822579050672357570217467955313902589595621716704424497741059127875299759318146090771722217556338200773818316339134905074096403929421915063711105146335458264747289536838765954787917522061974760148228424396613583919195434709884540326812603192765717806301397794279479574354296629819021067326487409690360563574171162490659003874178468914581662352738474677240995516942996473558898638447557962594547785884602612651963786428157255923283298775926010566057149182685607940412829597925856921969132480776314019701890109960228769588475908756782959720325437997712156749325247852759476190908825783860712770477611590916751886167059732976367953195197974729437444974918141718414825605306539897160267842208448253500567863822099347857981560022058593212282428116463260723936912598065712578914017585422747902269323200759774013803351361751691933708210674762495995128312894528196118502404465524643674622544624484739887192467229828443203444254326989158887793804823131376127330760663865209838267588929261123760752163164955911304501148706537149000364650755098399398290796780458260670291026138760952619319675917642805434596398609895104316984098613952695208453714565895122732691339099448207707737015970960126253970189114204675430861012009439535480923813663851248174812502750937777823063780262047452037443867508876687050082960058237008930077144172159094469689138045510057847124556231846248554509408584333796332518117337369315871873666401321513992093038300770422678147977612335881973232662941568129846603046764228864848875835116384428414711883066309324120697550885296311700627733527210871019573361833952470640028106151280558958862460664667618422447844671464724955739784499363842699428608170161655506986617549101402402304003230029508073083554128969456026280106034745561920861190162024457610233777459440757856336293995401067469657003806862198588637046811150155572993248800339228211734597485153905443965051394058689385940981034076063695858474654849173743800665395119702463909180110751499903426467178807535695892888843143489903652579713481515896197240184325176037023227851804943130040530521942153187588253608027004653197092990354714884358974261031030190993386659919369467977739470426527547403144249005066555319929554379359427728718281163759263911686466586962876054407784795417793069435723335364198732849503368408981048906313784582727851562556221699379176314409652188740445883562513512413096044965928633366536497653881959098566430712894500926523785511795831821829053522225028374293946234171848941188761975745739039413639861171165997799987432639641368004746487123058290340091759501199165939450121798897411841076866009252585253745101788056196912489870718661179094456612645277073447420449730130686797584485487286188001057298170201161183851979523640522366220586394741258257788215071535370727193157419481378722702516303264941977923710305857136676177580041460515370741132339994824171379609618101238514085733005405120551994142266209135884319181189582867408983210057666795117754268826295741273319180043485851260324687660391833326733950455900799681329877421686532031819591684177991393736661875399748338426611211225222598299622079206906987242751552)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [212690516010915964745403122748622677129,116933333969617100732574493059120497116948065428618,156867321842132405853503949265734345877,38182514128550852534606702510192612450649182616562125255144420202400307399998478203432589072972421864380621235350,312791155741108742486530228184767426696081244019123648724563966237243460467409045050622376185305130896085957644231831,312791155741108742486530277076614798142206034314752464038520756513087645354663146622635944551815282198242106298967192,312791155741108742486530277076615162392623326638953261437628285922882640805945468898796179266642108242795582275560602,312791155741108742486530248558111493709818118880713623706334031202325129482837959992829888305303911556081695707997339,312791155741108742486530277076613401752596205366563797654497841496272675832192285447607049819785612777859598828807324,2562385147831162818449656029783109922712269027898694013175571241863605065863037126795109364777040681687685530671057577117,38182550829014212899740341070392485415593600589486230732926243308577676284541874871617033109562890747334396847262,312791456391284432074672874052138203111035521742407038956249441924358774318882749595091711561048148722891313010287775,312791456391284432074672898496570283375285849287956097267894903951774493761400079504937338528450571927485263187649696,312791155741106502741788099272404908492357168464842470958053992448176903692913107003725194701385749069096873982272673,312791155741108742486530277076117474905796247672597081790373935672987189203865798905195480574922122701229572923434146,312791155741108742486530277076615101684220444584919783685911796439474513145947470617982605268353244466977626172531875,1486468365370321746775119793369729260954788,189558958430671109824486210813452627871618114641807042843456591028055359844851592506496986732142623772812962032529743846528099493,446097317110909466358949038,45367528243378641375988291565387741370785159000606079458515116686129193702215493785417267891057112637373344925938553773466800,20445897042735962354718315838481586,312791155741108742486530224107710138219040522681151748661091872809259174428769233670310032281296433165895419780244659,40288013329350044787892,2824648595313297358520123523674199400419266740110621494702347979367604253364378102220550630851757166695175578936947090618,625545331550394435723434538452712693783498876589193010212518243230581602970508672090288058213045548765050185646712000,312791155741108742486530277076116078516186418724448852034539089388542427401882575100589854849312771950964009993348289,345595068398452834392351934956759006707743606631543044324376140883371191772355,4599945386498047025108113586679924904766247575805057435941712482239645241997777066057181409268100139736144083952584467652,2562386379444708430228244132913227990555912954922218522948509870869237086068211729511242981588611450554787767989999609031,25151990502771689855203334876341448,36347989615260735199092076455142603,334986226591490000060922708293792310476,45284896247279860025886027850477194584945855847296935777011148426635387482317470458673917207117219662000177448975936736306383,2824648595313297358520123523674199400419266740110621494702347979367604252267939652887265342970399773364198627002212787410,20446451664059604868956127637316819,40891843652658051316932061976863956,289791500822561956476607513468725765338,1372133491951551531699563201354615676216539,3238212052350653812332204328565306770917383683493426822929133266938567348712637415465229283301023276902056278776239727843,232140616978426982589834471,23139521292806531960996851905939041488234633134986211284601634646979414034578961636452477689613584274087082101533616757646568,227315350279727460353154930843316856052,555406625929409567760572181243700776641781,81210161378834036192464308740282411276476789091204237840377953715743096292270570363709977243794121974,47371563053654512608503,84176427118045890822061844523424130972739972450176534636217841362718502469366559446814094800611819964801912775929,6694332663857071233732945315622353086419219979769395389706,13732465152881297704364014811889153839608921599601142277387,1742442458415276322546730273846432054682895,11539956796952118246489083757189219493754570205950169963870538780381684440677409538570518239379776508605766806076591892955621415190635793,4035078225666535759921336770358918153041631281587707815789936644626933612664757539815964509553273978405439431958386025746,312791456391284432074672902570641871793840729500646665169011795396473990557205980599604467643235285974546156137587987,348932653486757012514218377358037034261,244591987919657472651088113057507157280,388068877769407265973052707,388071239078751689385288997,2824648595313297358520123523674199400419266740110621494702347979367604253364378102220550874240672410515220666303157216552,127612784288133923303524505246169736489,348268039251119611297962568813996483884,2824648595313297358520123523674199400419266740110621494702347979367604253364378102220550630851757166695175578939363009838,38178544582784687788987536550329586555673472538732452937427302002179991608599075668597996732187401689002406702052603028677942,189558958430671109824486210813452627871618114641807042843456591028055359844851592506497046624498388065820532805093083300990395704,16458891953818143569227199245740157480716051769,12533715784276891917858790458292788741501527359,25963197755236404044468907309573446,186768216868048416360783676347496113479,2009142084206316353665429595411869469877576,1922010519275993548615007686744275989669194,28559851265248772581945684219929931,29856974723800044570442618154558796,29856974723800044444341828588971341,81851808363671560590140411176162909290930966701390,40891804031323239267053499924096335,312791306084559134549346240219107774113539276659837313105525369314702692755116092395932188377822304019515944485365075,16414829489969284127477427242859373195942208854,4549891071638355204385110300131858758770992471,110356576607101797107680383093341082296983585301849,106865794048233695948780820208650377383314146775401430406767962,21353471828328141263058691466276669593575197793880862959758394203808052948417206834685314706269749171106996087016732277662806029767910747,3016268536164266604342101360234427708220789828257075799388,957920064176400335405481564922562188691585974896371037,11539956796952613977944194925976488721068747112716459695763404382784201885681760477798251414600327782387447716645229040056486703594055006,2060145019929749903983484872032,16458891953820091007365321505732923084446475617,234620424716309014562779574406723249506,2009142084206554078047524597867788462302563,2923821086490274352327569886786342701540708,921591829993047712885147511673375922489412435538744578950473459047,388070943804739122054145385,1165254444261573980250573286358040473249131,8032388858218151860399957738628461,12721208360803031675825972201765590010446620616126608731688450718218244454519841344148632481697095073053254573380860244147262475940767086,2902012438381806820879504223724781080749423,1644360053834075383029894745736218262578545,110165402301244766850988711524668101933183759942563125894527508818723343932472549167869052297940105825327909669666407661956543191015640638837,32291636445128713828308099138692470,253903155390880392306702568941386442103,312791155741088583963230965970599358892025344885684937348723953457338878392644751299576629153273363888765928145528186,877157786054998457443349579475537218708819046928726010706394424701,552897581957288587299824839215303818321956326567628863968963936268442265032325718008931013171116262861300311303234943,372204042496676520563914927684375881088,104211139471815155203608649657182795974893809790430720429454963975826533020387047312132875525890446931317132198823898306104296147402818168197,24015393153007870083274670648599943,13732542972362586809673598009838206413953821458638454597001,38182550829014212899740344054331903874313453521771492091064677881103806222715392761875980789191704923217907000718,2562385147831162831888944835448328414302335069544797071185389262824676691789951364959048668423928880071254338920035493264,11196291815866810011968004041531986138970039697,2727403084962364701915673881366354912489885886415628907795750871248656306146485659,334986226631124637632339300220736906652,57290679796523623085652911546921180186369196815711303423773202608772236018130902962824721701428859469095813801281575444503197240201171066062998335497629,25512912536825775471960399290606400936110046931531453303989663,233962301564954213651403263748223280544,380166175515533659935478855948990996029751519850112417,16414960158396883545060615944640194498276402595,1742442458415266419026415990804232861689252,35339273541604490807566324430217932508003237424806448085807211201796613545,3044662113660530332674311239723988224574488444686371315611282759111610222663045944252312594037483574534075820096011770707452142658995,204715715527662235232439632857025095092,13448069266456191532894172636967067689469889468310529798502542281235528659605710434134853466771758866030237452396206460745781895070066101,23139521292806531960996851905939041488234633134986211284601634646979414034578961636452477689613514943399957946339481450816950,2824648595313297358520123523674199400419266740110621494702347979367604253364065880891424868940204627723763516805480555960,233962301555014424677034017337763702201,4599945386498047013908569356383714064392952898676143865789943607247925846302510963870156095086890997332735295010654758331,278644593320595867425281739901218278747926050733860478624069801983688388486589,24015403004543045903271312713065918,196734181383506071096749467152341542335,204715715834702797046487874998929106369,36348613544294680118145767288317378,1408686132440323059216875240782184002905206173704364391577884659973781533215264265151061969663705584768393603925900377967124377871811,25962752060549764190503218990458309,290370052970161854091564477485846026588871671232439751,20991059131031081632573105644743921791002865679715477258782710366826324630390195424899205135245312906183130826221794399200713,334985658654310537019091834345407391178,1017796326450663813898155357799849828476367701811504589,312791306084559134549346268739104201751867495247006191814207202440358805109662702869919804874027508459564336704234959,2824648595313297358520123523674199400419266740110621494702347979367604249710222568249819027397371048423698724204694316497,1687921509655585485557559740870208957130194,40888090232358596698841095709042329778470989714887556329021909732296818884428855444924145517709365189580106606036,42090544034738799311520509774598470336485903562763653616642176797503296330551661127091231764470691767760134972890,312791306084559134549346207632500820844972986972885693476893574358008463766287847676093912449390350818438238770931165,1408582107127341937743516296721030183917080684629999899988398937783013463885357070174115117777346795691634547892722111172956739025304949413225952,334985658654310536871517881755730978273,2341310183939242557876867318352200762369506,11539962343646423257538424751478403845395714161761650668890007221214827353172755521311405994863432752138389556177284443747971028154951147,171958839053607333563840755833905367578498160055262093771930118339380236849933414467105840375412259563946422040810761371378623994,4961156807675010476557154306069549463384297160415315036351756725659135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3586671439680725803558340817327264357868524538470398583025111218511980847865793898693805386977625170585588287993240782358396813292159371646405624860197931583863513384520108487755961323043403538988442481441171257359615732352404326188625238646413963065210026610103622836993231380023184817034354669099572139424835029838484024464933306258256579952970822081860375220607799130844782367616320713663048239754736450846269923733316860114449564933595237472972900221265681188098951394627363028351124864197767516153465038566704687372194468521749191287950192642012175519049540692585437460388585982386881410002410249467223442680716251099503044624820532516161243980834035778203048210375314836831644820080205112091699041912555280519225765629778782542214364213560017800338645708164561624835927780361743632082191716698117067094822608525563742356414235798733906222436399785002110103169693422345558257103971571316529314062152058921768469835272701001602177891146983972047988775140684928334732355303711132243180460293791425900798279012190683625703891767274105769462652205057313076142686011372652241881205530204488959436399047748332912367556229805645287121027490970090114241722714093927164310074587546745184008107322752340032708539592099013578623123661145671662360391437077610770973153780013169402761867384149647457899180837178768867249474196344377914516342667626790356668757834970146043873298063648987659642115685043113745136271299412822990976021247277668235182143464581855985359612496736953534320138676560622550357363037795656336921135317287712545006084725135186858323726738746794434785261460265015319595292784255516364262658027931180956578514080422780908618530805117031254078764994978740942481954176708482622188161532274428529571596992458081937939030785365756393950837513511338866776537791465603155491388008030033163156522076222771912537885098633337284115065946546501166329240279352246567772122753355269593041273936630081486670810677887683923027446528777999650312398116428550453965652396225876229427832812517441975726204143105245245948241511022412059723087609251210074424591843663104717540301563717305552869660049618056876777598397921949422795076222403552372099060691297999537867742929068854322845785897695996573695285460568531562248456251056806499725962270363328439011771321444197347439636281495533059087377881121107453269225881023007642065315711624503197218883034815998791883206660236238601414471897901317226642774490668031541191259328905289858640828420508583998339921582697755523939416053904340571204380562238687740779449613350009751615842558552766804558781560201220606297545202527535846078712901508627507248050484029254001951271602888215614932511987350615909004419914843907231231403824333980571708483204164620676646591038991288624975041067703542356028922407633485780439764318971376158143367771613376337934202267633411820891435119351539452682629845978462829945987273904746028321206114376254277935672875620244462919903022759693668281056433134289529500982280805793314735355215497800407477728512734120722115404720564608600905274623333681331850753231016318188829990498626162330993374997986831691898248483085610310422221406198595553769523270397430956504402461417491151298396357659002456043887733815770385189098142895814771176696594571003137540370797712619309262210347579156810911219568691544000979973701786934822959024471920685865750369495008935796588240683063535731526302741818648673381835450101000106848944518982633855521111085231777872808844733352971788721123324957315924110937996814968963543614454738460653)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660953672000156857808621617237144615422572638713425617588777443780794711058709021517910309408820887136872068,14274088619337862504664399796668290998189958792,244591987919674398055266631612733236874,167493032161151198563029331050541622924,304674986698738475646559885,289791500535351403258168309819045750415,24015403000916268444427422236157584,233962301564917945434038917296322029202,939073597733162847466283510835968889505069810717857083382921520410728422323122991738169696386396032599602463165384191057303780533779154205779608,34014232647260450506971616765847073281657789413167633436292456676602259099,4660953672000156857808622345834322741776474074474375813354036227737649375394698041564186108983049313461577452,38182532481025284979168242214246554457219150104218285338458897324844503491236593042619130331240400303545357805295,38182532481025284979168228288406688689541715056340382659287264819452270321996264651873743182547797968725353801459,2562386379444708457107369424685901300208667664984265731301990257205433491045992162066160310513331723050920265673594742705,20991069220411051460429779765148057294265879428284907747787152990228680361784299374485562391284501256028500895779690062653379,94535371519151499325754774331896330116342037658839004531551726904362545558681343434181890405220641724657322271944478707668201076323269060605,20607260740140729520130635179757552983974815743]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33641861776272994198675631807340359133048112561913853167134072546250545895397870223043647840791575929300917599526986700159366585023806529845615243617884173513112974671413684268486286766263847878560050247065066527640692914202577273389160709909182347120442707124865685410458519230567138316196351334901830603700138854759427876399634751423503765354946283605709873322843071462509567705065507657107513046788728517281096537285413050400507582596246598250773681392608849590777064348447165965783820467154041530796385139219149048152612816636094731993644997485754598674125831887366596322216243435694372540431973616332460770630607197467373232692782306242276248515615279579717584099502423904427708718310235138342355778999926944856556354893096979744230224514138136041584006209035603308805287663922974773448311506011915311762255289156657400096398841515224270058537516798818933797990876944178712627041505022801099279422790912878029705117067649373289478198052950616583896991296847205287764941522718261248261088061707719486398196657806793192478595503203046974615143005415945609199917693527830165067896885782037603930907231373184678056778565190106272347168788069630026813761621563467593809372926840533586381853167163137520549345200834588322880663484277078139707743726221692110704468732892112318113902081211051322109124170222691753303654938207358558831575647008220357130047632655693836239771103498906918240620420291382744150181748594085367216075508195463529920020888845595750527945832462864964251284648752338770949197961184424170013423671040241774488084847934598274861658042548463952613421171903791940729127966009832719643672690956223036329617294059948746780265451092078729870203002721107852333886904741984400964556340316742841374338290644265358230081604843232165041226058196054492679563217099648780623230341450434932683197653034811038547299085316005655114651131290431461500300470569179347042790761024344916152498381619828959530628171389076414597877453236833622199170646494701127870388021356539739873663350555548850587390897191838331674539198009157902435380538671388919525474914319986660387896894830172845253021921247008931964267078393704699675758361076089194947474846365917223839052419951622407426015600225874423905562928817244982735308108063857408235258708580795743143506966184764605463333528112751359726788375092213768744556181512625899948373903599163574245332824807194712456411540993507136146531005528208337231424337921677500002508562201039087463624872607665881544932218611875089535122093379535324048167745671804239093305547486207740081334508930676366396202357324570208576414255761327846110534384960737016820392054332127783992083317960721640109156443637266450704715428351111694178981600035179925360729921333260585406563705977940411173298488250955802595964878341480146682405332093270908340920053444992577189183664)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [265862394982954168886102676221156927647,233962301564954213651421275933482199200,33055360824660260945275590822746882712280536382879137931073813814246861302233330855836478265519933483778131575826650757179564,4035078225666535759921336770354844081088932663925675895642212963509280963418805218596186120572025088116985523022443161773,233962301555033768375591555938642798777,29856964820278106415418404123224294,69453621983530474570522034425096878639199922065636897349190375861239354477207494131366405699729992009,1677031148742571843706129654745170036009290,22068687892321207279888501615798604,29856964820278696837386727805331790,941986671073048572063879070445656477575505,334986226631124635123293915403310082387,180786690887019920381739585985157638484,5516518345920857878089835915608,2744207168399913752238682650976444156225881,2674044787859239593324167932250,23139521292806531960996851905939041488234633134986211284601634646979414043560985413390752761779588383313910365640954526935387,344805736732580243959976016073510668996492521986159850427532712325147003138454892050747390171758397770848652857813342,233962301564954213651331188545892690271,312791155741088583961929295905162871151029203658277543814308273876549651502124300820460324943265702585665225196939616,312791155741088583961929295905162871151029203658277543814308151270913129302419055542181787793703216277381480848664929,312791155741088583961929295905162871151029203658277543814308273876549651502124300820460324943265997895719785028757858,38182514128550852534415197254048202044803369587192082985145052963446002380630407814967882862586977492900425869667,312791155741088583961929295905162871151029203658277543814308273876549651502124295503304913270650356334336932764035428,38182514128550852534415197254048202044803369587192082985145037996937637854298536907659099259657397969953564502373,38182514128550852534415197254048202044803369587192082985145037996937637854310500202990266869263863014999636158822,4660951431707867741017480133550805913672286326561533567522587646110551495887512202099774368178175820987214183,38182514128550852534415197254048202044803369587192082985145037996937637854310500202990266869263863030395483302248,312791155741088583961929295905162871151029203658277543814308273876549651502124300821028252224045019233990992178817385,38182514128550852534415197254048202044803369587192082985145049970290649126941231333920385498928346125208714848618,204451227295577830261674961116114085348668861484101520501485077530753674896841525102215478724321641920961144821646528559687248235,38182514128550852534415197254048202044803369587192082985145052963446002380630407733917479865082747711980774205804,312791155741088583961929295905162871151029203658277543814308151270913129302419060194479773038489591473771840515713389,312791155741088583961929295905162871151029203658277543814308273876549651502124300155846327050807766133761695056767342,312791155741088583961929295905162871151029203658277543814308151270913129302413614347543341135113404295982383873763695,38182514128550852534415197254048202044803369587192082985145052963446002380630407733838244446356946289827692783984,312791155741088583961929295905162871151029203658277543814308273876549651502124300820216896407894668108733813845240177,312791155741088583961929295905162871151029203658277543814308151270913129302413610359697054883410685990927679961016690,312791155741088583961929295905162871151029203658277543814308151270913129302402721988569582747455646094622651867834739,38182514128550852534415197254048202044803369587192082985145037996937637854298536907639287381259355958997132880244,312791155741088583961929295905162871151029203658277543814308151270913129302419055542181787793701888075779375936678261,312791155741088583961929295905162871151029203658277543814308151270913129302413611024311052775868622442831209832753526,312791155741088583961929295905162871151029203658277543814308273876549651502124300155765197412391831250463801944942967,38182514128550852534415197254048202044803369587192082985145052963446002380630407571578967617143582898252366850424,2824648595313297358520123523674199400419266740110621494702347979490209886232868206733294348402912039021240991172962396537,312791155741088583961929295905162871151029203658277543814308151270913129302419054877567789898826099984646587983964538,24957425206979715608114619276869395184163679380383486389341440128265829440214341867677706058334050967698472495003703546325371,204451227295577830261674961116114085348668861484101520501485077530753674774235888580015806147479328952433753355687204007893379452,312791155741088583961929295905162871151029203658277543814308273876549651502124300820460324943264374384063120284952957,453161253772665061793743376348905606960461805090408211879147596514679479360794246190862342511943814964043694953572734,3228125138764376825653860894299670005783283271145144663058228481296897832303833267122394148262179613279315939140932053375,394058244478073342975324816198690186252842196074241658762468079095420663717352736522687797177441580171314000331647360,312791155741088583961929295905162871151029203658277543814308249356620997647902567086907890538318764685839270259304833,2040869038460854078043014711649919653896731037765524892148308702874376159469789841936163205693167109116235061099383888647103998699906,312791155741088583961929295905162871151029203658277543814308273876549651502124300820379195304851095903969436191795587,114632280552881329773004107718750503983344391928792295728085624193344854026532528199792442145673512532574363956354163929542735585630849444228,3228125138764376825653860894299670005783283270240187668582138503949686077172553617593858434477607469687776372031926413701,312791155741088583961929295905162871151029203658277543814308273876549651502124298826618331265890565028352530669742470,2040869038460854078043014711649919653896731037765524892148308702874376160474175210339711681701056683226451824848285162723220920576391,95714720279807669989881175825969588617,233962301564917945138890893369176205707,30994037522089836995798518816287116,2824648595313297358520123523674199400419266740110621494702347979367604252267939652887265342970399773364252670196935928205,764334258244951545682264860180712128350905182898448633265866104374178830968686641193320994346043939225047620906718356370304314822537071796731121535677475220,25962603507745049890820435007547798,2562385147830997679818312476672615776836520763956168797693071398762402010651083342262661137351216194468079427689600100783,568963797815901823855887250849131463933097862511870378028293780300437375505834906507223686093248087042496,1385352578833162265796670570674462030242058534684439320355819904236783078646787446075969087939,312791155741088583961929295905162871151029203658277543814308273876549651502124312119303967022521039673867641112603076,394058244478073342975324816198690186252842196074241658762468079095420663717352736522687797177441580171313997915728325,29856974740725743986936139547650502,171958921685603432344915593464158417779640425896241783420833457783186225800918312790934727148222127864330265043905339513454569941,9321347339181466525010233219956230874786595484534532294109130092963466529460712861679919851846848052688169430,12587670686547076621560213644209190667969325315202760996936620561708768905740470255279109589756116168568752519829098515530644887598498372876207499775]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 230281388960687747480807321257173433609628890945198435469044317610602685380058753700271780286479213070966333142105938889251536316634528343901522181351691680960508317244236274345543427019385875635614106164948465062018849849013966631918278959389987291411116497801177566988837554993244733207298496734116711597894528188504758842077842222503099010416140753744374536442517240164871986461822385222850487503765526834428089974035536532697344168402026538118689607524595544652817909390206554665973848356303595611365592202610333683411850719051647227815224914889049538915579857652456924059474295321076710452273053094895018902933181917914567103965293032341300909917554327637928571140155313088598890235901253087627197890750281061084191788824737409814959961119392668510395381580914547915685009200909549453208941199941556331546413461577756951491498602433443385284874215222129761599529559507306585634035055837661164914535039370259105983181678526350503779284662489954753877542665138795008505624947307094775381666127505065365351479859632186978196902437554923735945058022599738892291311451541774949595008416364779939403274642989825301452462876308896932561851774983518988583209616080331379745737653449161555675856276800766347942019182341465486583219348753406671137970822098665762282375572804266915028488765262232936309098972278209044868800699409972629554437723248645064358499665255998564805223359234596034423518675349440018421133657896112896638014088266207371361313266612662697299740493725404443619733585554665542266344055532165340733663717800079087396981509731365841921890975045950305636733077732548878978946203858477548985365640663877459120396638208222564247388869754005712442161481505379137449074188827228499771884567134980079094684804526972440209434678135020002866379782147023525353667027778390003282190562516192947666107992167592584999853791230223647198951556047956266432648940872843638146419302874091013933039846149209822433497815648331360476955363369792193796693902972322292147874355701810191348202531331050169422043036721108069754168518931330061346660497230728401999262210477289976293792702783107098159631990700516088702368228451148286164819397206517886158717572160122538075446050884106783733634079016244835529043279849080647455012142319231274397042558349793509123651083733560065734610166019813989890417965059662361132455360046534871086018588899277495072649469550935821682505725236485180510893106649248051647675290156325230043768309027980740672175424589906878811708610398498895801950012857847317165624620266716523964024041025001086097953304299536532782458772060393208342497798796834471042286418479316634614995315703948878746325070425505439535764686199691842810601236317169130288260341767766116612369242711939331391800350664407631221918624421886090537572204732711792463468989876542025386381258796816312666882568618241444753000245926628795809721878244640011251996519792976365428122331478880967688833626625350192206906627832512421840054028850827859369376815973277827018631278502283032588221245198837412667963620403651495048476802718311352217672191393418189117866045426321861132157513)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [233962301555033768375591555947501169285,25962752060549764136460023461882509,21905774882800077508576728863320718,3169263123504034410500541164175,575683852328296256066370074203290652060109324259401658986906801977670182162555066369726691983447786891920,4599945386498047025108113586675850832813578603632520544573122052246733245129712243995656767071078813035925537672795368081,312791456391284432074672874051640879874625735100251656708102621084258318168085401877651247584154989225878779634756242,25962603507745050016921226989841051,11539956796951374457588558358465929955784322296803307500529025813765423330234209792096425712787809482025268058452962342852716616141089477,334985658634503496242735624575231208134,55317535860921028050994064495716016474665747678215311128465639549172697510995145572688849145269099796226698750826,568963797815901823854672867865088612684070250430178192064025862319845609588825818856610574622998657084272,980516218044207988565208050545,94535326080625659556565470072552898226902943629215009160682779192372468933613987204349612411598332229280653838394904163720173029662197394293,4660951431707867741017480133550805913672286326561533567522587646110551495887512231810335311027287021913746295,4660951431707867741037375552185115270031446952496260957511176060801467661808722549606751968515591852754316152,69453588600578926522127135218103072399332856904091656478017532263560384889884035695840314365707398009,38182514128550852534606702510131733590051085010312374643941766895752057324478706444110921822164700840540508367738,55467842586218553377578991253910534044419226978510406086372772083568772512340344661946788899682135400990948567934,312791155741088583961929295905162871151029203658277543814308151270913129302419060194479773027607930913643676253137791,2490029344076893150522299897643780546208177771721944807763468572432649754797632658770982472705599869170538705928534637459603351251846,2444758685671766994305384023985610399951753,38182514128550852534415197254048202044803369587192082985145052963446002380630407814967882860963501873832283712395,568963797815975158644886902781391039975588516420021710684435217148603040236647499983145208727040986033036,670519418897289239574988980171868136772216545452600205,312791155741088583961929295905162871151029203658277543814308273876549651502124300821028232412166621029810864058903438,568963797815901823854672867865088612684070250430178192064025862319845609832234578618350141879998058965910,492563259969059541006022559048033069817160299589576867265460018998930864239231695477907329112065222187130526667746199,2743953286623081465093376049549105279346559776721787792976670593244983626147856991619507194418650419028964246609434094488,334955235183481624156906256048474765545234347744358861447347484526975540301252074172303124318682912479121609718868889,60127351070441838501711737667841376082434246896566895403499928538602830396696853078172810110058742236639968471962,40888090232358596698841095709042329778470989714887556329021909732296818884428855444924145517709491292566817188763,22478465324016283362044936597906270448407017690904885600064885499862905865403244475347004930844185601446297073810867623144348,4035078225666535759921336803733715589305821673519874873616989554127827100195531661896443679198618321361179378372602604445,33055360824660260945275591096186598107593291149476624657843884136853467477085566985747915576620679616195769700234721203694494,4035078225666535759921336803733715589305821673520095783419980186470304601717154700750183461960016618812089541354984680351,22478465324016283362044936597906270448407017690904885600064885499862905865403244475347004930844185595400339738106820623969184,22478465324016283362044936597906270448407017690904885600064885499862905865402513635172910190715409392494452052000575297006497,22478465324016283362044936597906270448407017690904885600064885499862905865403244475347004930844185601446297073815266743397282,4035078225666535759921336770460770947294045053634827912944452026004212329189101392659071024384756809122522372542275103651,33055360824660260945275591097221224982726892946163822379276189820801504386982620221999012396852583473337500438226354498022308,33055360824660260945275591097221298316022041017308418090354636662302262814092497316344388519538542521444407947665581942090661,334955235183481624156906256048474765545234347744358861447347484526975540301241183804818600081076152668722760823974822,492563259969059541006022530531022160089878101997550534930369034990532754446505373156390955620805910916981367599377319,334955235183481624156906256048474765545234347744358861447347484526979194144640939027523819434212931275361444979387304,5416985386986482934854386129942848039883169288830274163313397574866341247867489278530052811893592843552902677957032651689,1366734840804053956537292051786639048027050,33055360824660260945275590823614635600232817079376510704620123640911321976360129471595151444875125474123574983722554674490283,28559851265248772635984466669251500,22478465324016283362044936597906270448407017690904885600064885499862905865403244475347004930844185601446297073810867354708909,297767842154862019380240144239126162350,3712319154985114579254540716010378044114497311539753172040430220699827723187647830378230593750367736440654088496425839535,2003795266946496588842850656000175609654192,344805736732580243959976016073510668996492521986159850427532712325147003450676227159090007686816378584488103127395249,3479275619725248328994404160306048305324993458,171958756401406623439559965915793945667139425501021043893784748522082525257044975543372836575797994935400441182353745937027935155,3044662113660530332674762471829132958102178395970666130986940075419990862872396508394992349223811789727773747645805686039174841478068,360820050377098394852156813496118686702042572666729306885969123725614141733800745516482577922266972342982908529624676663256263605,1676255428841500322103798932101617597095948158484556726,107074924672382841248675162690233555042119705486791691966163897,2332246036804215900374415359562191453559487294068923375087175944219578,171946057998943107634706579189578879872690513260498034666552604709840510728193001730238661838055028770951482897060804586542570681797504510907,30411318517638058633253197545557016937385961976133657874886821253215911380496469675736451365419137419087127957034999822265276,22478465324016283362044936597906270448407017690904885600064885499863028471039035924135596729730681978990915611832743811460029,552897581993989050660190021750188148953175747897373125362267850272950098857489783380518386710005171282113772046625729,38182514128550852534415197254048202044803369587192082985145037996937637854298536907659099259657397969955980422082,4529336991394108107160164582164622184487462111147219102717107714649089531364181471458032785048106360846456202279654632388,337644682622688423273093164504631356357,2902226445225170931660717053682197175839689,4035078225666535759921336803733715589305821673519874860137016220552507202862024118386628342380046110090893137820797479908,67492380610020579504373141856725914113965583627841521225577897812782183792210442395076198988208526742681842461669,67492380610020579504373141857454511292091937529254244308428581277267478873792014590770518893317323544353963092968,40891873363220765341768491141442537,36429713539848189993225188093340652,76360514105272211387500395981534822549490175725999213903585256305962734439231848349701044259140244142747939875821,303958660165636371364708911158821145810238962192752174678405975697081667586918874857506306941457853058007802186320523136696691711]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10363074080144934758665096969807462782351473165338418938116802249985303471180114712267470563035700467157984331612400421071580787255438270693716802311046698848658250248077359273504139719024193353185957468089668960598322058931833040349544200166279147072843076881482349710908851504877498405320553212460303564056294381341498260227214101034494031608581261454081236001813333167170411788373686687188395108997134628689457226028676381772178300440185475628664088569999062585215177395268728280187889871578046881322895785300445412349641140735360330085914850521293331382127963614606166781881764932674753187318416068253950322145246127311374690514841461800001106834258611247896615021219124866828624056511722579418959726593437545449164223607824629719910305730154618712166560664306725437736113933532975664294813919245539753806109195899572229531919422585038692973217746858901220850311139257821498278655393466870462181642664475641476576378750927641245161005606821748475601910387708749004101763869718552871483966026774926953201375279801027897407109425932564202196477266099941353974360216801273557006901000787669974945006199719384383473238092871688171195377221231435400469493036834402519907068298026329645260065698585699697468237972543491350919665721135930993378365404677711022963631548093427675701961906488001922621131813697480293148222338305268884835497576740124350901989430694630258892891284136746872178041093855611108444841308861571372406804681788843319449877916131035440920099084343875771416923148813922281546315120569057262632089623544209466534772897300489176889297453859350747557283455536131647908380418080894479750503076963580466473504942428841534146265721284310912387727268510812083646540570337026821575874220485048972329070019894841431979856012360719456621288995043796054826065501306005736524292726549650207751454434499941603756068103668773599032836200757548824376149294676394525887515229649305466639680408144894520142709842673139885110645645381014671837873015975438659709021213894058927303282523101250289116622769157097064742231930982028654171048331654258311367434000677533795234928710567100639687911322008546439445759877332786852474648334341259715604944166231800813272218333299756861217638838473300958744260864792587301066966837602593840058585938384874003840072050763898874011556713628604828209512664996199555261456806702284392421051760421503927216810195209162578851627663016081986811542902085916592470890664407198195270610986330117433233840979193218211372177366242139878749273724341672252391714426597863548743801839959247924372015191423639805327921348570825626548820896009237915669871354740847606031881029281207344454952599005898291758972433761842943954740772002666279433343592089206561963492896525846468453920564908260701681542662965004912722610854769015479206177058503028622534122408555435878263816209569834725002512462049782671172058373488345288716343195194081905722849819309166227870114311383734834835466709607922051812559637984964593190056486321295896399543928173017792669985568320474362312434021313908581987071158414963307061393197016945794148680134925009472458372874529202352633326121445099753410976725081909)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2040869715382166119257580038411195079454275815586536049036404740234374596003269810119102120688131361716975785054516925247894681922573,4529336991394108107160163914566812708082332922545118112394743663978165771057938598843912698629496287121916466245780220950,8238815992434152771529924543057362562739939407695498196481676979099387669947563768930200071802798674643364938,49586891153579067473636124254286074319596529059740250943109282430504414290,552897581957288587299824863645809694470021685789613820036303084909896401608734208682512080201998584009904438712053077,46028584212168889699706927103186301887228480987357396505427767913199442827555810180132422333415194756112180589358119590669655,67492380610020579504373141857393802889209883495788011123840346311434903660071635230731365904999485544095092420038,37105478545343608288362461010012908815334145814552936332144703978713710180428160854706341408172041889009815648021925767261686,513269047543659743155173435206138032182508434052248802753260838066945470855166664318150610433087131899697663235071340036251689903863343139453260116646666593055807745535]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 199380749909807613092655190009303658201393636925294507292198861223438749834398250810618681656723655932271819763498055249283662307097203493624966628426351888634066625078641406051015960155233576413165973107903424770645683346405224206280600339489154215682335379857239951973378622190913084862737481114000232535052319799654866830554168102826451092635205842934564734710440266083109155219137498354400215340266455849215920832979764259894530174129348179447390461074400729244238158765423349708897482468367714400333917841772574337471121171374950501480536644179349969684624529782577835731555057953340336057430805633407998019928802351850403936303098230464802290764098628808356519711032681565184698048446676394663617296765132789790125070056965513698721176475846393976248392337378344071283972016330034878137428209294499295490029955809686953065188192965699181881924953163179814358387739076234247848248678783668225858009750714613889739340823310408489474173721432893070055995422100109972355547495613226609571680973627361731919601664304545690626836232058825893695274413702595188422893716029447411228005129204713974421134784533935916873778058880689241677062487612225844431649964186775203690803658860011608050921740128433999044445743974458648829133603149351703982925033712232761223434604122382969473200708992130178607308067489389470348700685419864897901139941557522296744320459011839786927334704726230313525100699533402156071337478246985585775044831216716686091969926592996675667716972613531910192584232778644056426808610209921377953644614568927163698624218922854983448807406781272478483680682894308850913436511982599196992682654866366577861228583487742752112982689260289834089495084627041611273810439560440814150577565691402205958961213716469117962724636520992880646321862099285629059542804663321298032973791176082698713844510885900034173355329376237694872936766926343647042840223856726888154225703176677098706783355946137862526847182155748836734151985249884278207345792756901647656416295259612336284016654711720779957383330344013258695246649836800643106245561468873693270528078908360399393520856122934915279910072234072473395159408788010420887952893237258228814288596297132236073577949503353761799138887025499515806818978522565997709854063186179626645700153615168088810441793150639788095807356734487266845562211634285982223012694591737248542525691115316416189676370204931128750832165759440199515821078995680503236793855284610275292298450130324487581034985818852127171234705272429691542807957282128758162020648316113121327814911004931337136334278152907288604683599239899973204251114290894610391387623601595097661561924516863206670139734185851429696910181326222774365700113664822708893751951002097027996543797272136970038641876530724024446803537126008981900633845794866824)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [23222153288905313035865841319443137868213972959239701971760115394546612380544094739400347445130279084311539936372681196285469,344805736732580243959976016073510668996492521986159850427532712325147003138454890056905396494385031173024627680194097,1005714842826434664493398992072431953459465259728454369687704709362718221429145967882855170691596353121842,312791155741088583961929295905162871151029203658277543814308273876549651502124312119547425262407059700235006363414067,2562385147830997679816124792055094240469231236368609638926812375211320355245818316415126756822564390673342884400425185040,67492380610020579404049110074998499875861882024027020664663341833829826185956379814427726978205464550073102872478,1005746011249395373807312854241237432177512814426148022668308763000590181589052429507696313135641468710864,8238815992434152771529923328792961379953770265106938639918485833202596325340487761657192528279925701489045464,8238815992434152771529923328792961379953770265106938639918485833202596329992948035891788239655768588059521003,360836163646600863852777615872266881835113821971837777221798138803341981359403520401755656848805015715104580948608728788702965755,13712109923971694641238088525963292914434645252727505672346961872561949533782189880109505157614510113882372046853340909584961842360539880236135854079]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 415733936063581869741379905629178921810228765921696250428630028353263014253365880518061632030139701193511236804202952442326631229445216872578014077137874604721015599553901124595313601460043705282734627552922308865821091615579229688535414007180792306692683628678106292551586256747617242393975069959156860288608666918790026266683960838345177363763524057638839824168167100873337904216701916592317673545470008358674517368077460141361024941943782637246123955938341948916736374666307632410693891891077016982231560173512480421739189480453163177813469670295980997418333306483503173268202125026309677741430909148023346049511359513015825925329574334928198610917566697700725860873457134259325744814297973930919660414091229237840863948184948670182656176352258943920052114628988788826036940239158310946265983244905633893795274840197187281518240782902852315076526531459003960867053553791334528480735013725128703167628805337067913318580240454000900742196946940209812271637173720176289869244347160651355064126387626273074897742813794311876894422236497685951724253765733274926493700302255303988900297386543610808848127739020996297545318105115535910280518053737027897573890615852890170125024974648923309864455820466915106992530530306190821402367070514812489728990159238275753292497383312059879936832639141154552797041090743274357251760563892805384178426900725967352923043594801231156425375461363282022983982873540428092692789034792973063146880300815025269383790850155267820059420383511851877325289386654444286644101507976875738514862373487394858051155256996753953831802021848815107914171572864522319374010623081086992067743931466322461155675614559534953534021576425878219081404684522807516973966945072974601644924004255021440780634168514593943585124958576024811505412348393489142737852518945481629621242772860989003202110963255308512049941527806902152510280132209743901790185211070265098301839290202389541843643080012964042615117149122672596110279003868979975972401354723993191294363914275594831306972826527389598823776592885413373313011860298389725310060586959285401703404228590611098783140042490787280994663545527815846823771128836972358303469308794660441619532363662277137261205256946754434936965444584528369153303773898915493053206747558299075657606159527946837468647091258227856911102433069459364812394735640119091410918193772919502991404404810595304052289814739217765777690333576440001679516556371520771904489132845998540715127488598284378090624089458748466282499115364074838486768680392624784798164762892169552845784781825739927889180148548927348715855457878683428014166788343436625819672498458042803051150925942346693606821519789692859328665921747773287024871023876912305050772985551129855750718323045882898220571512756888099076149308285326543396930102601962852818410630236847818858007583572261737)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [29856964820279730287382827313311898,568963797815975158644886902781391039975588516420021710684435217148603040236647499983145208727040986034331,620619780107341599813061331961729205515763340414121219801454077029333672890985080324957430252842467673413931508019396,38182514128550852534415197254048202044803369587192082985145052963446002380630407571578967617143582898249950933222,33055360824660260945275590823614635600232817079376511256719391464155699011448597931126658194953387531120688538002837163061480,87771913553183071965581815421635275372536297383883875149655265534972955289868698133380516774863286698,2582562669242649678239881768917104334675130673671953285808608335677375999659612047330507996456329758729814256908540948907,315254232085284384550766817494763712669609522311242823489022923652424527699290224420944476269050271081156086662803884,38483182627598191473482277525791218357331507238026370856143447251296804777967689742579855049459362782553567244717,315254232121984847911132061132271806155008780002636488647244856680846075053682025968255802508983024284048175541629358,315254232085284384550766817491282025048510147726732647612594517086404480514603468724739958498308238840249524097757616,38483182627598191473482277525669808962261110359330411595510017875657756959805949623497715299136057771168538669489,38182550829014212899740331122895736614707658720948932859575199628088644750369409114973254680607404772912946852274,315254232085284384550766817493768762647364845045576491319697797756838426419017648070662356621049645006830016300954035,315254232121984847911132061132271745446605897948603022414060268445880242478468305588895763389845219943289262878863796,2582562669242649678239881768908949724899808386633246162682425495019735899489189339124218006746519594433147262563625578933,625545331550389955686703629281864795258315983654111313013142674651115311420767999094672470674412238910414943969980854,397742645635668722782941626,620619780107341599813061331961231882279353553771965837553307256189233216740187732607516966275949308176401398132486587,38182550829014212899740331123259964788158163113712702766038856675296332986663353101907184730525202148627595768280,6037057321083684120383536483567359099575237041131815662775385991949714791666411599681190437330182569910710759,6037057321083684120383536483567359099575237018093948317693591693287941708902618353149131747409928453368164862,568963797815901823854672867865088612508824014472843453066722124769354430650053766280201713093423870882303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 522743751880200469530552016736797415817556001025839411234877890752242949079620556584233022176290810267020796054753576338007386482252018292745254676029171810620442848555221629114383952455943807692590083594987868826156816185172453378418627331493266865508763630417761133437328446465109069620127404259869163416187471580220638393946065048564681344633657414422959464632870263719167846997660049222598051813289873498996729432002075001370731759990190022741879907659944851703554459703423681147181276847207757187713338472038675173230140919075520240034580807718619095269107223677332296944149824672961052779370483691657861382187526783648128382623996058028327270704672952511076124606883532214822416032700408513106497763981470465738096290878779836442026180762698438287993090955971247223434815772757516175469222539423773308696389702742451483134572891511378178154279401206839933373962072396244782895936544824390688223835696744407361072613283066561505268730152477579305064984120079923564779721866820419340753954594501631668409436356709654580791350188378884427016168667998069788821775682371821192475906957353421434282632405554398413699685698628207198840871325920763843041608414323333860628819225181282385668788740899711617067436471073333335637861854426004172093320565796655108138780713100550581638820774530883070006770857191030929735629919356213205926289362155542253584225218098771043967462917923769191397289463127808394452005468080418117216673974962765568059710675029464928454402950911691890010506463660432540383488919830130042155332087106001490560137140569688413378413633886678873574933101651988665479652151032537607608498999164994085396738346510836014135788840361699800096094181983419636296287416603463796184779318274756385550445016150108593247349143602030964923885727051541416695174107742319475068552483113647613355514300464818920300537993269618834419874745361643436356082796022081016481500118164880145853890141613261056452232847580327248526571583958469413606368262802520298792614166906320792854049617431389345913454507955020363243069385596431839829564000090995883350292496332436717537100150720451661993452976578501689611673185934725400317154902427158247356415866590291850482072911518803170685860168331706973591052714920086019922112708088846975459826799404222911443364718832025806787452045472127972405713290568191801126362718916236589913291195352261014914573894498178906123654953967280576041912332665711706417787196483400348959181595953553754300619143371010767687899506818688018341976042174090372065322030878503065749670623469715165142054620090799438177081329410233267588626322787141070476774816905830236061433002165373563188473983802061461816673892732323879856971802170885694894852120048823618450938696511492716129769878295818221470294825678976928557681808961073719554191879211201008537046338037023616046355917654770428903105589420308496162022591907650103045215749892)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791155741088583961929295905162871151029203658277543814308151270913129302468064179278872997603271820800229606797879,568963797815901823855644357952053558293340872905173113716754658571323709257709641753723311006075060335160,38182514128550852534415197254048202044803369587192082985145037996937637854305183291026939082842052184408422724155,312791155741088583961929295905162871151030108615272019904285621073338274417247510112689421279984871363465389759640398,568963797815975166602241129206453057656272991990270601098353767746325457207020724274381372981245751964495,2562385147830997679816124792055094240469231236368609638926813379596694748759334891408061142438186504318477016638014206801,568963797815901823857586967546969132511378705898884083141961989597574249500157881997367144562791473591122,568963797815975159639715819469440067480921517934778839691967656583457413040525047770148414805778494501715,2562385147830997679816124792055094240469231236368609638926813379596694748759334891408061142458021350831442269239150490452,38182514128550852534415197254048202044803369587192082985145037996937637854305183291106167245356316522001966674773,661253098997373405133592056877789067368539178002085468979492443727995456115791857462589651335964358356078768838259543,651402597448274785330522296852753163917269243184469107312505370376934025672917554809736084772243129445877111840682840,646477346673725475428987416840235212191634275775660926479011833701403310451480403483309301490382514990776283341894489,2562385147830997679816124792055094240469231236368609638926812977886709602264616205133720643450876236576233357999731749724,38483182627598191473482277525851911927065452651695481948208970025367719554938755530314287935640832870145199289181,79967838809715181610922052839616897914000911711557036491409365587471023585416276752912774490841033757484434699102,2562385147830997679816124792055094240469231236368609638926812977886709602264616205133720643450876236576233357999731749727,24168796268961369464092360017977005328633765275812153385179213991524484887208590605227844064951802005370158559971642640583459137736782688,620619780107341603640916986545377234481522528065004726754468608938760788873475445505436585745005376380627351450530657,625545331550389955686703629281867162945325694137165735309952741852104998791968600077468559709511613592461934002811746,69453588600573953107363633038205453427388818838485181452987374301559663277112255128917174002976404323,4660951431707867741017480133550805913672286326561533567522587646110551495886863184799498143380770297925972836,30412125470724960792187465020298267878596689912851279927701530553546183663900246878957845737739433863861150426147447065654117,4660951431707867741027428055436314384089578415198387606467495571769933489342965905828323013029617431304319846,2562385147830997679816124792055094240469231236368609638926813379596694747663208663409883953805229920409830836294450787175,1408686132440353327342353315242423090305703405371497497623171544199789606153812647063593463901518033421324919892765179128214552949608,20991059131031532993053694296515332017923942288331650162088455205656123381838298396675372331612982915838402916313771989381993,38182514128550852534602628438543315035170872319744473527050322196255261518577611776981807037450653779647558431594,1408686132440353327342353315242423090305703405371497497623171544199789604345958253537029210678939858583357745283816562609623524291435,453161253772665061793743376348905606960461804979939828764390519201789246374598552439809216371647351638523693915812716,38182514128550852534415197254048202044803369587192082985145037996937637854305183615634626842539423516560820646765,38182514128550852534415197254048202044803369587192082985145037996937637854305183291026939082842052184408422724462,38182514128550852534415197254048202044803480055575197742222365853678988576324158949213762889488882150954038834031,655096535529186767756673456862141627711495468741075242937625547445419276464241821221026188363764344714183558572389232,651402597448274785330522296852753163917269243184469107312505370376934025672917554809736084772243129571986698842256241,38182514128550852534415197254048202044803369587192082985145037996937637854305183615634624424097236270966586323826,55317535860921028050994064495716016474665747678215311128465639549172697510995144923562610145587098834728489431923,38182514128550852534415197254048202044803369587192082985145037996937637854305183291106167245356316522001966674804,38483182627598191473482277525791203524183398618229248763620735059535144341218376170275168797836492111232536523637,69453588600577931875654315644818761634836563262411455565715937568125503961930249376846289298956333942,3061200655156321286937381337861056428724471282635051949555452250484373034266909607492329301641928655604471769976809142611330677715831,312791155741088583961929295905162871151030108615272019904285621103270559548042281219862394694339460464058063070016376,5527941436435529788316165508989588195249275799030518747670346590336613250519526061108949863415099548695474850570734515065,4660951431707867741017480133550805913672286326561533567522587646110551495886863184799498143290693907332051834,4660951431707867741017480133550805913672286326561533567522587646110551495886863164992457514814685899539985275,38182514128550852534415197254048202044803480055575197742222365853678988576324158949233569930117448235352424821628,204451227295577830261674961116114085348668861484108933909183825659846898076538261367041214183523709983052112070753595970681942909,20991059131031532993053694296515332017923942288331650162088451914647008709491371015703125419448482898801366487241086526927742,171958756401410318279095863677053599890832935226012878127828557641575075967740351164133941070562719004388596394179644793655767935,171958756401410318279095863677053599890832935226012878127828557641575879436762482120773349382511807799283046229521056561897780096,11539956796951374457588558358465929955784355683823457128169481183672793499123574418639073058336134315712553597041363249807108689585353601,312791155741088583961929295905162871151030108615272019904285621088304782781773835337456662007323984436974174997689218,38182514128550852534415197254048202044803369587192082985145052963446002380630408545134628592423763247720428581763,4660951431707867741040359491603573989884379237757619095945748586931405835326612808554431597329767736264471428,656327848222824095232057176865271115642904210593277288145998907052464740894354706136162868054104777062770053585417093,453161253772665061793743376348905606960461804979939828764390519201789246374598552439809305505748622283072690293158790,2562385147830997679816124792055094240469231236368609638926812375211320355244970871761369956959862008969434992357075432327,171958756401410318279095863677053599890832935226012878127828557641576482210174572707149946279733298651099668680984531242875728776,38182514128550852534415197254048202044803480055575197742222365857332831976079380031721483727336269843536489329545,312791155741088583961929295905162871151029203658277543814308273876549651502124306801742877435180392897407065992049546,2743953286623081465093376049549105279346559776721787792976670593244998592656132314957958584964223626382061493604271109003,312791155741088583961929295905162871151030108615272019904285621073338274417247510112445953136578537054040429200257932,11539956796951374457588558358465929959338738235988160297934909569381404899122801172352081019183678695957824604874481799143050545043977101,4660951431707867741017480133550805913672286326561533567522587646110551495886863234317099714705904903297020814,1408686132440353327342353315242423090305703405371497497623172096406912027616480687508116873564066661709710690616779601924436307063695,38182514128550852534578183509139814375056684615303913734767454680079668203899984490890862741867952173164005536656,44045416305798143902851173522475425622807931233731604844478652798536882535864348817870107838657231067773080763866609526879121,312791155741088583961929295905162871151030108615272019904285621073338274417247510112202564221334716954909866656379794,5124467356060794516987663682187239944669189419097903364037583115522017693131729635087652323697839452630764824622144795539,4660951431707867741027428419664487834593971178968294070124542779458169783286952839758372930826993145953235860,493794572662696868481406217946051935797197543333952599372724497717006604276858367610470433900199969655040548320424856,171958756401410318279095863677053599890832935226012878127939174317563150474304530957514143231361223019934972462460202689964913561,5568289090780637735029539246153988049127361429338577051903166510747520689443904703726935932027621636183720846335901021082,9991675825642608384884401836752975220538160029,315254232085284384550766817491778862506520188122500661910436972388917721348964284310059056143982023724474742798922678,7358112523893965311071368104996959994687889309266318688403251718878017940922509595358305403885652831283295181,493794572662696868481406217944062642851558396765331070380137214356604779673668976740708558180749671656889586076988384,2223853053441294927700167638535326790947579625512392352920876367965407084819945717635411435249304607758799719593221026867947575030783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 280667793465412177769202096128651390756636634679687473307933851472241562829437671848007842457143849201194813499482927701381995259440107699739977179099979621772676085610934417116047162663035493214352997466320080413106486639614772416165159839608860526809434144110149207215973969793416537563026813568072277813392756932065169391655773085337596356846704221649598265542371222394442366990174362438773633635418086048000281474050005016635422544267545272106551628245743245260141597723873247709851988984778946102795074219177673339616340261325682698584812509834136139764583509488709462246101688542789571415225935145038858288842308965071713311416987072049861167060632362152335806057153382268054758747752596318456110332924388735524849527638130409818502061492517449801477774194196614623266451780378060822097222380001889062534945709250751355347574289420346048833933860315148454094685306407769869403059806903014364988174761471722636450682740072168924008255078410001558571885873782369887879911443540681396332779748008136440760269845955886870715679741104090335298719806227561294483927195708013299641184815911873631526578383232677775642544501834409541189162114842017761007752320494974010975181800129200652280054745416767664342435530230575607523955237578227154746307487452506393440190819757730991690531640818203698760368390766001894658396438211854727210847197727682423678221036891961891020075442260628422393321274377310003311907824584618411768773568925698704740735354932167531815703950687913311625695417427913045126436008082936259589583638725251624036895150678911277483474461744611685545976602861649131998542895048220337093645482704764575250422365201507376255599302557148363627211652339013574195934643237787235111205347614031619129815731330047082303299147171948512473049081805506334288996638754655001870629443639645041797056168084021404701639544688478114446559472570464318419354865450341616560272759207971064294702126456152728536634448177195642135972159199485381783695072113835068790462006031084820094856748963221385075396631878280114813125966946422955412129990029111544658114344893075762299410644773450992447549212586380541883170182973328526136758292958254425650808104580110463984285722054465918079149871667138642674438063096766759285966855653426178130243872678430892141932726725756918471944593061193529059070200872194340702296259168571369361869017281051579429776181931158252224582352377306008025771073988980712173327272953085080311493562759264433015714164793127024156370440908821921794627444131860421873635039883212319656051400655644938125856851637341339842943389784524777678578450879075802923717917559437870660921731278297912677757172800986020924126638679676582453003701045548912174931313523062993846596262274963799823263748799377558099177266799261121702186964182505513260494117044900241822360135463473249738474538027606763770793969382717106532793771062895033903634509582140830136072063544632104658000054722758334162919360948393134724535749651257923606749411150188931069033528298802563985613149119567920141728952278039157458991734574089717875583536249711958246048982168843541949650716696462129443964434508806492882704977173638994355220807903764159180225)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3046560694211391065443679110945971091816855393113218553386406265657416957398180730302321027948156982196664085199246701895,233962301564954216012694589358972908880,233962301564954213651421260540050715986,136959585033678019264198983145384728274731474970945543103125426850003998848521671229601700722019693793376857946459406588359459445681464391032,233962301564937288689982695524008506766,568963797815901823856676341503738101113027634432047070813691499339063969406846881813478904176039757460931,2562385147830997679816124792055094241258470119324144386826460533108963368658717290571775893865916628195864960073440802244,312791155741088583963097479009535665656372224213134819084309533065190794217295287622814698402959742580672165184648645,38182514128550852534557796237897253663558708758783916106351445859342095516562835229000926003776677047676788913606,2562385147830997679825694548046116173057001262563693611444373133177915269999694488455054634915373816209098983553288484295,312791155741088583963097479009535665656372224434044622074941875542692315840334141362597459801257193490835147566724552,2562385147830997679816124792055094241258470119324144386826460533108963368658717290571775893865910582238529256026441627081,312791155741088583961929295905162871247371840737810594095026920545527754963222325509006558503973128317126388389885386,2562385147830997679816124792055094241258470119324144386826460533108963368658717290571775893865916628195864964472561055179,20991059131031532993053694296515332017923942288331650162088446977731185396021381192526224194495802533333784057719243048859084,2562385147830997679825694548046116173057001265277570635537522174685680412505140126353413656292849649637314503577870382541,312791155741088583963064206064893653879752339166174146546781409450419787787026050250159884541447503923666334857147854,38182514128550852534553723161380303804609696046658233734986284997420978169928515627624547764234954218555490547151,2562385147830997679825694548046116173057001265277570635537522174685680412505140126353413656292849649637314503576259769808,38182514128550852534415197254048202056563945402564769786990590886905243525783975281861152161129532265271801263569,2562385147830997679825695582672991306658797949761415043750057081214825167052930739551874866819230957939836975186582812114,4660951431707867741034390034348181616773644513906713393279667378279353762876925502115751408663439022433088979,312791155741088583962029473262893846970678145175964564284259932163513261209549538401334636878938427856021062523401684,2562385147830997679825695582746324601806869094357126122196898581973252276930025084927997552778279064847346414414026880469,2562385147830997679816124792055094241076344910677982286427760979344258471160991649410637813748559214782842694330568783318,38182514128550852534415197254048202056563945402564769786990590886905243514893607797336914554369721866422906369495,38182514128550852534529279226987526381361116732451581015367437461232302790240513712627434744465406898517720544728,371650791369757827897385070065459803143345880927489621067070479724454639823245737001075390438582976139104086950494134877846353369,312791155741088583963064100138027448767362630014156844307718914519054017490851987365256071809726498386816815025206746,2562385147830997679825421976083608812582931162449740387683877191032414544562180335690922889361231744014382471386759280091,312791155741088583961929295905162871247371840737810594095026920560494263238545663960397104077180481414373383226897884,2562385147830997679816124792055094241258470119324144386826460533108963368658717290571775893865916628195864960073172366813,312791155741088583963097479009535665656372224213121339110975957745293460709751777807477879830748472294431613379524062,774433391252485403091103254887297329628219413512204703261100579822935184893419690651940045051827799066403838309447812670497972728365607634974181,575683852328296256066370170542308897507183916670461186215246135898297423975504347198436586567171647321575,4660951431707867741033893196778994886563756884561910623401087881392039260958158597624019373902843691195807210,2562385147830997679825694548046116173057001262563693544037923844445735451364017286042398390691898929076921528868105467371,4660951431707867741033893257487397768617790350795095211636053713967252981337518636743157178243602603858572782,312791155741088583963030717185981773571800811048537909264685932834104840018013492899457099118861800982411956216509948,15502009375004599149977357007170418878148688204853224466967638433380935864606795109483272380726223426280638311801652772098435347974606790536177195365605984384854335221276898148424821618175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 65976949406673931108961001139091359621375917027772903887395016524709059364267984136132362682629985561743082653979915885573286968432648209340001052520216967713001821157058019973565109537220574226594189093591399605409329769596511316746521871487164592185925570272052228828402325910128760737735828665836194653477710512136936607111539880891148724571941372035219742347003019063479248260504760525070507051322606307529484208920902228265155951661279075051110605595957996861607043241120273494924343192351372387700205879925514914644875350911810279942461176625457194434190149343527797836505733299149751121718218003245268038965359788578896916535066239797352860693136086533644736287161690651148034848164381792991521304569559226418134988467657210177076439664572020497882944242081676799511098435580352322779641879595356165662727626275565874191361096726684412427548728570710036051269811808002058947912200884967617425696787114570139499493517079043138629420500260343254981683577370803787631972801082858237588257269464596915016901444334436180419362654089959243171964801972326256987418110705729916376214878816517095606338757169422628257985864572094667990308942235853880671460503496425692547777652037719921989356073434738998991406099332877692659534577984075224659113678794443693664327661891298223506529136608296282938933616574463681048291059254149507722852246599712354804850516964318698296972258666320771023040496363291090356348217754897719463480938240223039247388367848543305973464578127791107868627536039146936576977472246225722591044469617981071024197918382955072310565856270850594426291784156158671224106872391864290260647718535922133575320156203148226889785174939231693448050893027351353058885209018080974030079267352670853402794601735725138989354431149992039949066664952718819632589669006954005560380085978690019130108446224041742554332231732804193015643024998161271193921059678570831614646598134858001617873441979035608390459134822355450531505264159763763667754662626293357256056626725491525738151813091547051703017819278828631851492360082949843398339230938690746609338555866354924479892364683031769254373354161823886351745715021551272605661159149876984558448172925950852715942931812413539596962286498650684238215982867339889471491221544498503748327642716925211324176111200375001378196429324179032031642679909565708033323730143664788163517904364180204499169866783534329511049305076869188578581978067877391797165278871800855936927270602046909563553036122029895329475786654893500923745600940962483963288199049736299938444047581237883450915217473853544160318764025225693342781225608356755600331059394685558427457362039775313925575575780475410389077650497826310047060356544797631156245085769420560706998935775356487657173982451062017995666889752906185378514456194791026520293992583302130231346994210398990630028400519658678184466151971449462586640016184590358005576296600111924631494706598043556701708505729118754709343408992712999458623211268086777062799796276767439760984)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69453588600573953107504436218718029921023881156255745948936950602913082202984235551070796368618567292,42090544034738799311520509774598470336485903562763653616642176797503296319662625385601393893014138245545166222976,2562385147830997679816124792055094241258470119324144386826460533231569004450166079163575348269763075061174852475081045654,4660951431707867741018475569269919138411294266012395397312481178423038698882149366769311647527703201443853975,312791155741088583961929295905162871247371840737810594095026920545527754963222325511278228004544442945210270938674840,38182514128553313291812777961328893949213869925591001892805578366204678698308391464777686387044904918158177056410,568963797815901823856858466712384263213449371853156857505487886753307871280210747106474996474365503190683,568963797815901823854794381014394426075574405709811786872881667713732209245634164362437400325434133034652,312791155741088583961929295905162871247371840737810594095026920545527754963222325509006558503973128443235975123023520,4660951431707867741040359916562394164262613501389911213590509414957901877982133082388396227715080124903831201,2562385147830997679825694548046116173057001260753448244306090400852968722760440831726145330610770824423157609369004258979,4660951431707867741018475569269919138411294277530927298560923473507822976783602901648462706962762244884117156,131005322204248407616818922511166195129309999326751273820452333409530493319882799011637446532687763834225771075446264370799655985491449329325,131005322204248407616818922511166195129306444944195033553299459138315207854431695862384826062502957689030209474834272243126704616074555537076,38182514128550852534553732113198559180769254722210712049254336789710857580159343885907294503774016152059305375532,38182514128550852534553723161380303804609695925330245406479214981500143227900429957555710426903069926458545780548,55317535860921028050994064495716016474667183295380273614647505461390934153086658597792808267756485076812398966679,16414290452789936258657891342536561171718518724,568963797815901823856312091086445776912230235324517661018696048056741693246612175449133596924968003811283,1677031148742571843706129690780564124743636,28337477643101929256917,204451227295577830261675037272630507185873056647724001296262789850635369622164828552229386704788113547131198057571151258702690265,38182514128553313291812777962725283559042818073820757727651862810966480681532196070403411996395655183721107142618,312791155741088583962863851353409863447138096729270855246263643149901716970871864870766962187739252094102917177522141,3712296990905672186214345972726782208252802896883857931723995962891467972137172556185218596132717967322775991567354279935]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10362144355490813621224992252323268146551129754019525366286063226221159057387325407735137050351704399986143517402607586908729105054105747578140440403746005099959641842801684786917485477575099854090239480979865537851567466835793574825994072229247413756031600253006680004986230361307772540582087008203004884156960812919483808312531966025658460163026693406833573872282875277338674548277865611987413883826148951009112534978710394386597130279256381358189205250974415883270069842456826328646024160126944900423371457480283556957074965539924717317918402844116387668097467410213550250567936140240872422372763854924993135597205293975084360056543866663426965138879445091989237490570500300451728271186780083582224216931669157762212489515465703309149468543123909022065682976449608335960059180800313751120612061893447495293594208875492302131924342975082365762969892069410218034047406921427423893592597488893153027588348007225307463832386527203855757320024916371916013878895874662927615237096173869211622736967956431868451652094481239710467571806420941050795496038461312687259876327826634628024397574150657285883795579217245023043679474523479498563607770180290252305690624802736480611762200755359192083092037407494647070346124909713437944446560658958309915391427243063973548197513427173301521753922755124358739201847130248724268010258406512104841826850527175782037277962916636101611684809349884321888063479750497204831948867825260809101442075901043951983851047293301508257597598183075056478620440592150457681682252670149813655860046524601298800177390835967743355866848433229052650674481663622830718177604392442359453333735996353458230845449856059639692308352746982547138018831269645385217812043297091113646404027482313445392949967822192213108319808103723155773426852162067493278385963847827536471998348741010148341015157525798992077505657704108075974913129723458112244803524813640152507785308197121511194917789188170688404187043877247276631487433035015492523701528207322805605807604734336945156025477691332915098778928148157722537300117682148580912048667928229550487878105674489195208037770235383759137403483064218910412517959249441046061529227858008080419619074351924272393928595532062234460980596487920325862082311525989639324595264609983860807781696055972596114330451250768898082625902973298494612762022435528887054478485692821176868233335151806381050083705007786026490740720922032520261490913647841604176846964566680716696709791886991735336940395964953097931191398031948939046432128818165272507035591050776946208764256757289577926727074919233658239203831042731559209183723542917025665130519877248820435439404095700785559916015091726435546586383447121228213709441438984953015638527374306619936713053453492346828091424990942790122476376627944645181855612813539861424089599564721277064031074539557942121641850979416050449790574946604873534799331860368810660367651179600755767077183783385361889668777)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [46276480200465233199556135459933215750306874534685003264988275622512474573815776263048052666122548437260901977388681990879287,3061200655156321286936178718920047618090684380181124784183646439163708668120186634312248490772592801553752141226595044674991862954040,4660951431707867741037373852253491030813198783213648260045358592886287472397248296236457396783679056317102165,4660951431707867741027427994720500808324356712458094475191973713092110489945004870610659923312352078344599642,4660951431707867741027427387525295297969969818490709665364273468302448929710407649516051186589636705258682472,568963797815901823855097923028804696242905571632752961702044543782334106045829768514530389454131254376738,171958756401410318279095863677053599890832935226012878127828557641575879436762482120773349382511807799283047262682848675143727396,12721086361305560937940508991355321774279029515433437552423701657536711610968115192284377625718256833969224210271958628142873208707725611,112398250862280871218756276127582812619907469527861011093599581570179423271999811614486849235839832105793630897292517637532714577525351758130,131005322204248408360537210945117550542817271043944428901581085286290549995460409026770184384787775909408445973272590654625778933410325182771,94535326080625659556565470072552898226902943629215009160682779192372468933613987204472212054867603337949321600566928898852466079197999249717,127613352363962674435009093485245905206,4398207114772507318418181807370458386335895727354599481304030416777365843970487164837965110341083403198226369354311776569,312791155741088583961929295905162871151029203658277543814308151270913129302468054208851860988429583448399948994951482,3722383904491949172892689173315871497354299862285985764635162615059213389177675725522146416358854435762378441628995139899,25453217183572402057328557398332017051293926171983367642020950740201382279933985612367993082713982229675218740190022543194428,25453217183572402057328557398332017051293926171983367642020950740000515024401612140146580270165596236057394379581990358858045,16718699344931398835961789934739346713224057003289250867080740582275878765688680570019738857668419651182514314748950336788235785517250880,1408686132440353327342353315242423090305707480935480606466001121053807798177310650069597005082134937420017195624583890782777119979843,312791155741088583961929295905162871151030108615272019904285621073338274417247510112202534505936595051765660548970821,454392566466302389269127096352035094891870546832141873972763903370671925179957840270604595996089073483053577575446856,38182514128550852534415197254048202057469233775231900461931772348149226050787312356391996890327090760220707764553,38182514128550852534415197254048202057469233748271953794781132553482210963767681682754852467786518279117097515338,37682752606192001229685666501814934217144481900959561907045826136907959947958569508887263308267098306450514548038195027753291,568963797815901823856858466712384263213426333985811775711189224980225107486964247689372663755181968701773,4660951431707867741038370077241129079207690761488318077639651009290861833721090152822845576495379910645365071,38182514128550852534594474822018194541641192270987865533334046456742287038072751793568894555265234803585582217552,37682752606192001137939000440734815557068049389532151824727496280515580156637879540336850479161166301437706567640175721167186,4660466868015708958616642645365018671894172440276874466708304963668080380127975069315812459688243721252436758695837284691,4660951431707867741032402198404211639501826194257414457997827749833128378760896821634073033596788966976239956,568963797815934417925360376094927317203023485244747573549136155827728726649574579913428225134603851118933,4660951431708068002049680522447210086855319119885975023287721399194684968974111061984944223733738028750977367,38182514128552493072790972893422816835785931203347367076663711409049028064804040591275805071371864934681264896344,38182514128550852534521141526870153042535528226205127919536193594570313333049850737392136828473754682162979912025,2562385147831162818449656029762728123725240448293331411316103768138301757053738365668704670561937884829789144685769505114,46359112196564013999182882842557177706768795723450435848077305486378609122750727363711512001012581224931277867692073525819739,568904646974573847487383135420533898577148672707201748618195428402456345425075663309154138424275004967910325746776412,312791155741088583963097548268758861058544647387321889107053969389363883979768162473219758742304050563437980261923165,41649088418933493043584225029522402397672126035417384023320858880805336239837388262354628617165142228740580483545701975963998,4660951431707934502859934251399002756918014198215120589555757456892288871286421390869326846884183340365232479,4660951431707867741035384559307851884244577254221060976684956768283098081527486440328884758795628922814970209,41649108596454904383660103832798123998540082877693097777464548327126407203042881383236454869509707867485384792663869937006946,84176427118045890822061844522209903617788516031612668333327104723850060329452783274503935224087542357402310523235,4660951431707867741040357791671949750666063676835861308486474662253354009625206987236760002334551497544677732,25440764036478681673862312792062338046486071762794789244517340437733757547807868447192704489117153743984907314166077717477388387902142821,45367528243378641100755009880608190355121410754882575635274259545515676357911236014868447373999300027237823009554967176526183,38182514128550852534423351863459177581865322559767093806051665995005855818829911368350726130300373036464513071464,312791155741088583961996098465457582750636199833319832368585531663749536638618595523432120542906034184280679699822954,4599945386498047025108113586675836905455906420363575461460634605422066301013438518364258687826532423917147878519092656492,4660951431707867741037373852253491030813131383346980383445871925348569923320564203375401045352476297291479406,94535326080625659557019440292807371878576783366735385393262789289112967706551728765581176438440873952415130669268557462831245256812178553199,1952131423417455082543748780240318891501181962662082575010778590724290028897937898452176850798569067976853517254333522930907157215600,38483182627598191473482277525669786718419290551296782394444265127869993913777617450196930522227810593407210994033,4660951431707867741017480133550805913672286326561533567522588376950676589302109166308426786805901782348315000,506202040035129564132005096594495608070961192669459094747683924587784338047334680682446694803464026562459143675498886406189785864909835691017142806773873021,38182514128550852534451870367127860387073080799404825100306386552517178926342805181195365653543456561842626869693,312791155741088583962563506694987154149606504560012993262153160367184188321003158394389297434810075701000309806578171,312791155741088583962029473262893846970670002992496432915975195254366370198864123411045107651424883636567708927113724,370997502838864071410492113043286320521579245335035598564534903983283783792027669328414280926538382367265905970546520007446215167]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 293531375591705259283351745288955904593773047572288968801206811880539120915244553095939860601990036382668043131253449156101638568025059504004935322030235094765811541361755742284231390956970011219407302270979948816147918638858348687086398776422948670086353189483022188141656196425110081871861378751221107026981915103320823708666743846851088217679839047339421695218855861161506197224762847220373966660010233659951429468621096176213770642145471197314371496803649554033604187497635024048022011017297039631661453935093427404062934805136905875120697444606076543524149184527486976983389070651922927612146782620397194925499356975187498901882557635795244172324827551149761649140023381807104667900604908634192203314796769174575979039391615467270190756131808242120979633167013723967232085146406137967186822394929473236766811184380473523342422511648913595507187629951033182286095380277580684282927653604340552710427143783755407040728827799016975990898434789220656725295447660253258562139106472316394127337415968029683386687338656732241826781953200523549358648252593214064929236514468275952295837606481310126596582180811592776118049591193383143652531724457945083366730273786403817056319730144298400103546893325760376896519862380963576597476350995033976158361536151532490355992098447269682271063408426716447890968477015037242558036201082169876598685850925185025096671357379692694007628679820599656842551725192024444665893912524561662492558213006146735972333092197926884998521412943495354337999413565203856703440284146161311218891373441932567934070273781401559146353044446929273523122656456021177019114314977349506056340020760684653429875650026985455031213388226416285888497300085489174227094862524802720198139048590875045740853128302017558499113009203938985816018415083876147136602349702209501936890288493907957382572864348102110103813130719025753165170066688035716208896942156646290559098188695829164751577427162201223945123856102505238126672820493641482081743245154651758195307551618961395854555852379352423104659673809684996439101356930736613102749258738407149707985242820730174959993273536060324814147442022085308680341698021110664279219469016532928302414015765276319279399713779714045121796935971466245428237756467384663852880636787421339293513008114976800920439603637262373341229138300564622281517143133995536080288486965379344820067970587773211076227617318475914626586042409608127991651012189421193385677986636002674757352261862280545143234118099324939261905507584688558095592718055425047183220653781546557722947221068616113119582643829354465797662602735795755770590432140489617812004015591366084818565370059002333829537959585976885481384473261724132320808408597211577273693660133853069912427650344598480808775137361094311156749384767300994032020899326084363386898534311778627044020164640573572401826269502971214623527223761190393515462011320768680274466942110915082002145330585974217796530348427430235198042532642173010750252002857267929274639270685890764660114044532449548790341632548000977216475216240789444803253478193332707039080743943593510540722999376163404457069907060126230481093971725674750354819406798452660896028)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [568963797815901823855219339834568804309861075869274513428008355982857628559154530385757795983723608521433,568904646974573844479813256291502529086651026236295540342633128024525410710971789654834387242873442985728497386896090,826535263452210327648803528109325588139132041755708960779418452583545667123776008474245829659024517348087,790699347577365460279884451620230479689185713799954568221018626968124997184893433348151789766678803495672,1037071269216923923441203102482759350282566718495766017060017428074142103014711137340048314026555586231033,4660951431707867741037871721961870297646966453276033256805131399361431239555178080739802928503575089128782586,4660951431707867741036877075489050724362655688779739615124930487059836544120134893509187396146158444367428347,312791155741088583961929295905162871151029203658277543814308224836692343793680826706972048677048648006777055603702524,69453588600573953107259871565562574769143556454204523079433853121259085772745491905015320844022430529,1408686132440353327348215516064082185640750615587610750928775331768122441593162972634954829640208025661133532841275462836892526033743,38182514128550852534415197254048202056563945402564769786990590886905243514893609419969313853755142382112534018902,312791155741088583963231043384431965240076674101676804936880705960832421833904214380424905391763973338592390963903331,37682752606192001303088821757961122002770107900653188856955079727525661220222987050508094878525167673527447229252545393310576,4660951431707867741017480133550805915107903491524019749388499864124175233751661108073353827437710188772178802,69453588600573953107556311074696347576573640957539638131655215556043289175673912548706341450697259895,4660951431707867741017480133550805913672286326561533567522589473076904587479297918107254466848603912074804100,94535326080625659556757137438508766947421017200685494516707408710268921307705882531788154764107861125051888078806498036232200078784762854281,1708136490334823363818582361760857159140965115501672429350384668334427395021603465091265833636448553883090815017680655767591167572886,312791155741102023252303711063448936291420533464220138692462372614423254055357006861806257875019981862344218552417278,104211139471815155203608650890449568787758729915816691908684649949863909003937285868669443599670790409642995625346091366511661948138577574911]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 35838869272864756527201494308192642504464702119457797939440817001312546968498366545929101865963865917822492148161503851821602492388688962216179197613547813563446967937301581311720816363745616937320606421895969759590736250191934709124900030862406340014365681016634550901686729269705860634491994351659179571130342886402151964641033149064251442860302662678123566565665210988829902946946036725288203857341642343528977143330417733801770775653421180682389771893736516232198691239055533143979058968752864051699351245604965561434939560498942821998936541486621224856899790291332935471967894219981893734135751689992377573367656945766227438508526045237643054349787435929502949122904761350857580103402437600411850436126556633281980993860185157358294676751620576883108259885102894835918423019186714163729230442680141395417825856992631419679342652461510212180735082301506002060344439022964010804046660828342031452882679183267744386998499104335719739156120845606145485147591510244077276245024625054166986043532002187789694692771014347432438643750658709681332876838212770474630874389274812595737417707838217414261591730211050196790371817311526051292315445580714005659951633349926162120112684517701821150794310135752187332442493935114115998968166210480404329600849684742965214265889255922217219888263117229494292730252300005931547244617160625651303635520811836816500591431904002821452186617201449638166705599726160168038477088708506502806944310354686126671212153555782568799656232884196179599349264043503641701305950436990029592734374642537134410330160088147151173622195452128491872555504858924312124039136033328546746793880817695693505717292598367748052183928929664794108104463197494002818580523836909637870538842783567917368030358419954281387548449757177116306262199503182143087436804165118621179978628901493834167701453575318799147415323875223963596840854649576785299678555585862988153622682237545031586933808015080975525063802245295785635144456085319852030987736098714930934079115696003631208100084841908519936541638207949223646069490023027789373643098515652900987358311975309205040113953630840339887679060555583929558552347934218180909545877962481864615367486228145579975875610425826158377492991764012743903107182221625652226123816113920153892999375688306266872430586289160128762956628972909993501258749825330729819258596644271392194157071723293727677592256175035274457899194449018341273347688510170627518531965946040018715101870864496227066905781902923574959338489414905811335716090746891572881031576698867687659668301757675528387398394211499692172866664585188501678217250263747596696397659896536273447704829953844234046108175406520374047223342582063266424175040222597878046616118096989574250273210838963720433681695254235764349272910289361859679264809846826158815249073942288322766740516900295424911429359884789099684146470900131494938868907587579928920119889144859290700313744758658489653893796723748459104531664293875028)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8478221264718500135163558540718087740373969293726138071219952773591196993739214037050546813254941]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 286 s22 15360 (Replay.Compact.unpack 286 15360 10154104943414372779045969616945878503940344377737246097144469506875109021140381602208537956993160734697728241434642828584269248467239829724398799110475573772559500894355487567618736511747357782585913983598343741538969874654935431122745387017621225395598515149641754905434234190151022508496554039029109173726667549495334289473746888388290907690710108356744465757198835166540710737640964841109171824282823919915984639545179179611914641329286176013820571737149188932145615951121542786175562172000287663376310234677995251141660582622588620576123210774847925832953266024806530139381937062399907076114168813873638136101918233418048940207597367545168614422235640068852131147379346302033735328157374556418215941783273258083368616974481082220146846808607670417932530497955308599453592118354080494379493138119511521247316327255518856005821894422981335574361644883741044834354095063512377286115648852487827751874608859962090532300991810758252863921734579792195364632240486021727615968036299009840170752786518013543445122471026412647967194892236884248131405763025191361933179418024936162469343668130170088065512901072348264197821742805154329447149853289773890536675483223702174331022404141833346237807401661474539101988454359998069286316772953933438047420006134675430262234478470833770689555767311564337561965073545432729984617246153747077547285585651733448527259931844595801605972429795419789178977657285904944420069459004434801794688374045986941419588267022491794666710931063244934619798476555942949971721141662645264666350045969575978732012)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980211279718963195607762556993776320516745268035592 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15645
  rw [show get s23 15645 = 33471151037801232743981757980211279718963195607762556993776320516745268035592 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980211279718963195607762556993776320516745268035592)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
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
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980211279718963195607762556993776320516745268035592 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980211279718963195607762556993776320516745268035592 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b56,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b39 b48 b49 b56 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
