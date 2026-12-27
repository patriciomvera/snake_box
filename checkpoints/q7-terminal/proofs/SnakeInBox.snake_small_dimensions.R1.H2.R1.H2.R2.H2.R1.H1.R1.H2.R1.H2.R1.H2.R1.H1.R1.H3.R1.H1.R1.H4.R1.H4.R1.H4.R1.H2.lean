import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 29139004497941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 31339638366229) (leaf 17044108140551)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4325655) (leaf 4342039))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 4374813) (leaf 52228882915351))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428443107331))) (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))))) (.fork (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 772530199529286403885239795752) (leaf 4374841)) (.fork (leaf 35738222026797) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 44535523123271)) (.fork (leaf 57730333745223) (leaf 57729796874249))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 61029271330887) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4309327) (leaf 53331750412361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4342099) (leaf 4391251)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 65427317907539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 118203876040775)) (.fork (leaf 118205486719063) (leaf 66526426882133))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398278171) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269)) (.fork (leaf 4342109) (.fork (leaf 53332690034767) (leaf 53332690001999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 56631493189671) (leaf 62129454243913))) (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 61030211084387)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69826975227999) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992841)) (.fork (leaf 114909770817679) (leaf 88520417976457))) (.fork (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 120407060602907)) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 101717107876007) (.fork (leaf 128104447402121) (leaf 128104447385737)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458746023) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 141300197744801) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4538827)) (.fork (leaf 4587979) (leaf 114912724082885))) (.fork (.fork (leaf 114912724033677) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609573945543) (leaf 131405532717199)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 114912858316945)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 119311441764563)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1183547452611514839355532492894)) (.fork (leaf 4407775) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (leaf 4473321)))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507192058031) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))))) (.fork (.fork (.fork (leaf 4407791) (leaf 141303419363561)) (.fork (leaf 132507192074449) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 136905775538359) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4456953)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 141304224719069)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4555265) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 118207231483921))) (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 1204235) (.fork (leaf 12080021515) (leaf 12885426187)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080021539)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13691543628))) (.fork (.fork (leaf 16107044899) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (.fork (leaf 112162266251316) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 116561923440716) (leaf 117661435084876)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744467) (leaf 2891923)) (.fork (leaf 3022995) (leaf 3088531))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2891811) (leaf 2891939)) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 18322292800) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 2891971))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 28522938444)))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 23691165780) (leaf 24764907604)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 23691182166))))) (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23691395184) (.fork (leaf 25704661104) (leaf 26912620656)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 18322751608) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (leaf 23691460728))) (.fork (.fork (leaf 24765202552) (leaf 25704726648)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 22483533948)) (.fork (leaf 22886187132) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28791767164))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 31339638366229) (leaf 17044108140551)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4325655) (leaf 4342039))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 4374813) (leaf 52228882915351))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428443107331))) (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))))) (.fork (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 35738356228151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 772530199529286403885239795752) (leaf 4374841)) (.fork (leaf 35738222026797) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 44535523123271)) (.fork (leaf 57730333745223) (leaf 57729796874249))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 61029271330887) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4309327) (leaf 53331750412361)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4342099) (leaf 4391251)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 65427317907539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 118203876040775)) (.fork (leaf 118205486719063) (leaf 66526426882133))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398278171) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 70926889394269)) (.fork (leaf 4342109) (.fork (leaf 53332690034767) (leaf 53332690001999)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 56631493189671) (leaf 62129454243913))) (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 61030211084387)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69826975227999) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992841)) (.fork (leaf 114909770817679) (leaf 88520417976457))) (.fork (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))))) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 120407060602907)) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 101717107876007) (.fork (leaf 128104447402121) (leaf 128104447385737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458746023) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 141300197744801) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4538827)) (.fork (leaf 4587979) (leaf 114912724082885))) (.fork (.fork (leaf 114912724033677) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 122609573945543) (leaf 131405532717199)))))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 114912858316945)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 119311441764563)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1183547452611514839355532492894)) (.fork (leaf 4407775) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (leaf 4473321)))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507192058031) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))))) (.fork (.fork (.fork (leaf 4407791) (leaf 141303419363561)) (.fork (leaf 132507192074449) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 136905775538359) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 141304224719069)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4555265) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 118207231483921))) (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 1204235) (.fork (leaf 12080021515) (leaf 12885426187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13691543628))) (.fork (.fork (leaf 16107044899) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (.fork (leaf 112162266251316) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 116561923440716) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))))) (.fork (.fork (.fork (.fork (leaf 2744467) (leaf 2891923)) (.fork (leaf 3022995) (leaf 3088531))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2891811) (leaf 2891939)) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))))) (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 18322292800) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33354678336)))))) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 2891971))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 28522938444)))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 23691165780) (leaf 24764907604)))))) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 23691182166))))) (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23691395184) (.fork (leaf 25704661104) (leaf 26912620656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 18322751608) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (leaf 23691460728))) (.fork (.fork (leaf 24765202552) (leaf 25704726648)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 22483533948)) (.fork (leaf 22886187132) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28791767164))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [37193103907136902041601,290172303541414093430067202,43893531317140859200334999466348548,513829190448619188720340999,550807456103278101172056522559492189647176665143087123,29856945013238511299420266272559129,2416681423240792168138723168320,244597423605448176702958263867608043586,25732730212481085184422520109946460315544105206901573592284804632250454121,244597423605448176703030374238472605802,29858083935002714665165517558812781,122303823980213910698657047717462380661,3464769509201671747809725468045415485338818533834045292291730668163220,20771693305280312827445610525757606,1911588589766211018007340781748,2535586541190792238241093783733,170826244593452073187050580340874055867,186104251986539797038821883895200616636,1050918905173635235550242280267536661909700,204715715923834479875035254791665914087,244597424061034291742784208821217038598,15239469293399838763759858444907892919862996702564983698032750584821363070093797134602,22717804197570936019325552790081808,2795589178279578608743152335584827031729545696354209435927,128285999166703519964845377171729322266,252573765135816230549585931142220648731,2466242550864079988654623822121,16227383606804815303860664960028992,310731275328067082968666522,3763488851832612090560235606460,70273807520498872283092812818892017773811206478375826542058610865567952622799577252315859131229082053,32617681022448050770376,124841732562700932181849331733576490370792962922839359461326242086648137208792153554981322,4536095224758256227553485591002,128285431189941412459738979036405207524,68632468243306819531141204917738552919072804370353317956559531472939848691640000243486459536322662907,89998927694590718128011279002794959470945792150232651596567039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 688265385324593462133181665849628566963628220286689916502360227047945531888739814686341555911907176109265314527951034623606239812037880112580887682171172162709101196101269925831860598738794419807542772983237451662004163910582938983678910175456463643424591493234391093568476861061863031467026257909910059055417343950749395191300271529073482346856771038042523153385578007366751302116555873341294453985688520030077451605044957814368629768560209421013581980121856211205495030604759806492302013338077762978064615194443594091366538284186657035109615789446632650275899998129453979720775176222993054262024537176216857959682126849333059701022114182599284385583001555609478716462781132691286861907896684106171544385051444728589298978111639308406931982861182557468974601302663194790580928365560676659885497757778435341578654854342413077117779305738198364738049643005597913934175697581975839138981461113147849194998178788974226723371799026409714888252446260081122999176404765950801923413955934659461054775681152371170451654342565149165829982507174565673489964498262483205630001947800372020328473799450298468013481855439296255272993120227542530873425490945182532243010154748630742167499995278107152724474212043076937980426409810306336769439478091038481885194934473039568834024468586700336649030202656747073323489623898717126984546005463223486142923891071844509492571384396423238365612915853733459457925513866157126523694423927356181161165528215852032514411561855882467112615445123384914986919528832796281989628574803857929348532664269403132891879538117819784595436631007199182748443485208813330194621676553248240106962014756933683675171945719790712389248885900846087908957968413481665157290211386138547045411700563375453161914341822477189037726257195887231912366878186353877661535093745024442689714299011699533719624588965351343128089054083495970793896940520299853199779675644276940076432723112334686184612734810519606000216201051814428890300834881746116167603359116584035344680525473436639060531451167773780383496555944689004620942749249137141884473612301909944625245793738577072109581160714418659217923930306601030321423414485713663229152665934346441949199909916012118807988851011611694398205108618632198399197660237414237785663636634540456289226286636539844396030831646827422738659857308692168109350444781630408699510949296240883153653386135907753139113118277533391135788909207561278200580614637829403645349416317164274304780395974193710796115895056192995045662065545832862381192138074036470870972023463590607609113843722504771609178378262177374750959336993556956695613080837661059207832956358235651889670602021222655186929312802161150572401631661226560058164038513483954898601893678232825050986904894156500480053356173894260788277982517312272162674544630014281347770487807839660519988675674298171194347979229612448558561520195767676469468598663023975039898804629782440883450769611076138075632758319263044219148497159545930859018456750)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36348583891762914624401709066097246,29856974738307891843248747082846888,329669314529127012267222960764056244906,334986226631124635566015799560618382008,1022703472242945877219088469046803203202925268534059420204085830158424126877693461374620472227,36754123136655471211105567013671846,233962301564917945434038904101108487080,43567269502090665129625028923593642,252573765581478272060221599536183153580,244597423595527730689204753130610758574,3169205089899514502266808701871,34400878286054996355003299541554098,139864740787,334986226631124635566015735788138664884,140940972981,145237709750,143085245367,110339658681,3644650234838908657026756776890,2439314167801031911181859215795346656302013,281815159004971260743622292214492959679,337644439194149424428049649083057312706,3644650234838908665822849799107,41216362200273177183272971102196678,252573765135816230549585931148931765192,147387618249,42269670743487100654289191162680269,2308629782568823610469485178274284269999054,149531235279,129667011536,146314007505,139865002962,212692057483959033993285391561339704275,212692057414605377573633345066795799508,140938744789,3347527697054309484932488565718,129667797976,146311648217,281811264772426257750606996552715342811,3644632100508856551023087981534,329669314647975301553575518833496036320,1484759985806680735895459857299617038740705919328588770,30506011848043778176203174583112676,2991094064391856910206391096294,212692057929625910616795628322530792424,329668097554835392535778668967513035753,233962301564954213651349200758264304618,6154882267793533346930356730734165266135311712500276597746,1022715409882580201442175235673987449138371620291510181881064562506562834640185288468178998261,27009078124535231222779,3169281252668872079474821174268,1355806588860811207703833259049552623080447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10740557092275558908259413268023830727116944479500371992524376574323175787019922735201330573575236843470589355309819699454281171536769638831581999723011502309737036580541336952875458355853029583962500620263164952309036109197696913482207760777988988439610561356063346095745226702807916918542592004069262560230941512752612462842395143336062842046574909812604257707003628355325661292247525138013966478213420861630746683088661962793506631955808695248762117491012280145050654812373945574431080644103514362017407310718685759016355583084654733014499544733511059754382964110730721735853752243574218383956148413349471868734791953258491553996118369122429551165448450437531340550585422231937910235841053185749258970430259808234546980565097172668201135500630384180187354911552920941241020468286151502991326075576160364005231606814505575924411782907901731337347616550249805015280245570100671393932603245351808233426291976008633503510010361384873179913228097984263037115018425056648964931415613852402543445952312328980770409992156647304892225235684339990939981074234639363182405128571803349735914552459398614738767381250748585210216969031586881508430751029701800031071413025438755705074632283330702093580852028450482253395370041639377423024450848469976811013939880597132537898827753694172984074717558338886713862419928321485873027350647308901840836646379271134950277949328235039158456827133439126234513348578773435592933449874232831693466582211847273872474501707549764715817996955226746825793196516200726371185131905605716725506784169344611135073131680657451308276491632649747811425309088931977892332549316525442885692404859844451813727341563395153437605934637466028395843874149760694135202083496551198004298393906459247357674476495444537514070696202085557830461798402718144970578840589825094010569647237776448737850905557524508280415494747480378522225673345885413170791251788410936770459791400543126079215388195328022314507618485863279062448774173385812823883625293895582656711650889989424839167427306101580263088363580186875763723125683229156775222384125625587718515898410249820544116442620171429605102799892385801082796467053279946363586934895887806600923412192450330797865684888508955171691981866565316651944678193541289867819662060651263841839248991117213818698978810974645344832369776749675366031611874077824094224122365061969765241952358036563998083787671701263094486105843346147699722973848640401643072524186330918771755962739570626480575945219975498727016198949717884606109005924632845590502246255142990246071807114292476452322328020671178246707233140102333948963088223372207390749746611487806417972542660983493951630652868302442608325351144680635626254395904444797464116643156350584025501142740808611654123098568359542403291731087277960794972515238031756423778695941555745828541057224179778300402513799398748950884153342142331351361891264788001753681133261397000621011837948807908844565956044740842820578693909234968833394053633070757208150443808150957048639348294624869575011207321930869392054501779343511250848886076802245726196)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752021863400093065534578922503,25962752094399687139706233443357704,34401264525765547754731697400452153,186104252075671479867369263687937561661,43162096766047774152942870219265086,186104251986539797038821883895201076287,2308641084901010426155525582032168899843136,751328401830199965595201289394025873053751355124290625,43242750948432238402841872903017539,40242836255903469238386607994999882,30830530399284353119650688324736077,252567355894381476621443718037472711759,212690516010896621932307325074059301981,25962722349988821341376621411570784,32454242362093741088905258800256102,22717804197572706780649241734026347,20743072342043673864695520837386038360581077006278401755315121955776693568483891056991770974169953280996732362742650427217007,4912455596463784758257670165617,233962301564954213651421275946368668791,25962682735907564155164629111149689,29856945013238511299404873109771388,4437082994599965164110731023485,2532091156969324458973786920385132105512968524246577529301241873970815447226834587332230035665439969149391700471803614335,25962752089563983807211123655054467,122047429718497046194311240301905140033911867413646,3961659608259324773984574608529,42594189297145527381072347183256723,281815565128544398711162796566763541653,35374632025900666463176820036080791,904925508308141388062141048328107876471500476951345114123027968932307913595538176881352237078197230441624,4912455596463820795857493038233,10220392070031541034862851487837404702001742755026350074462013065220415762397546594653485582260222515393139866,44542568424457712653901311507502237,40242836246231324181125711494943903,41945152189828673927506035142104226,372204367044940739490769006057225262247,38133366589275718217158620500137129,1403140792473717990605856305879029118419381591340283002903294165462621480868654931082043512740038343958547134171460671526853725983915,30830976061325863755319076650914990,3268289863133308068728265839791,34400779250852148744550678072136881,200727545010068633427437175704557556916,13470597561009151245349360354816754610335749301,10073608158608176458119758950538071137790762595719580082542807379499652698327883566937004394861174471453643959,30830530399284353119650679734310075,2911758290802529200292499756220,233962301564954213651421278145123488958,30506011848043777671793419247850687,2373977959347879584934389398718513078211778,233962302485982816232872466982086415555,4476666848432088471460024292549,253903155380969617994779963607809234118,24502874146735860711267074377716935,249905249059177049409469909313231000777,10073608158608176458119758950538071137790762595720182684309404500852980934112511502912950220983843018766881996,265862475865002157194043504385235358932,380176407275923842260080016913644009504578146004178133,2532103470998101184033692750485822150211248540234364268928488257236162780475583649009911521313417007781376421747015357658,289791419692923541869961864077247124700,22068856212264766416218882123764957,30506011848043778158188776342066401,34401264537855543892709526683784422,42837340469862738669863241236419820,10055260169681056893392532057913056057949821219834980741649432326403772465767699021589248487756735790822528241,10128652125392739181764078326562722840055311299488365737609035169264153997802530535447489081456259812792276210,44461359499843887198057040104985844,45110396607160740651623352146138358,138791064826,138790016251,138790278396,138790802685,138791982334,138792113407,138792244480,138793686273,41944676733798531495709248820712706,41944914447302065171209562179835139,139867362564,139865527558,139866051847,42269195287456958222492404841288968,145239020809,145236661514,145237972235,145238627596,145239282957,145239807246,9926824247184811881376666413238737573579782436412810090623601693778889634258220539220523207462126427514148111,9926824247185612888742326087776139189265213580441556998720127351398104784706743872337327448782568752375469328,43893452030941640426186517068977425,146312172820,146312369429,146312434966,146313745687,140937827608,140939400473,140940449050,42593713841115384949275560861865243,142011307292,142013142301,142013338910,142014453023,42918232394773811676058716882441504,143087670561,143085311266,143086884131,143085049124,143086753062,143087211815,143087277352,143087539497,43242988661935772078342186262140202,144159053099,144159970604,144160101679,144160363824,147385390385,147384997170,147385914675,147384341813,147387094326,148457952567,148461098296,148458739001,148459918650,44867007691916920606535985130706236,149531694397,149532218686,149533660480,150607009089,150605436226,150606222659,10293784025743223323234397756487071484107232834679735070421615908080797294432378108511726175959746537362888006,10293784025744024330600057431024473099792663978708481978518141565700012444880901441628530417280188862224209223,42269848960903835281478738002482504,43243404621879115461828206064211273,43567923175537542188611362084787530,43568160889042846643447563874080075,42269611266746657269405941041075532,44217594224227918884573400583509325,44542112777886345611356556604085582,45191149885203199064922868645238095,45515668438861625791706024665814352,44461379309302662587322272380753233,19148456740462739700920832449975634,45110416416619516040888584421905747,44217990394058842542234905365321044,45516064608692549449367529447626069,159526507950930367488157768059916391766,167501875925639862725580610421598852439,25963197756440607443559670334100825,37159692081219635016118158491751770,5031294213900534324130001360219,30830976061325863755319075576124764,4912451970867007620265117259101,37322020676646271670718814619047262,32291636424574613711617968346076511,3169281252668908119266956416352,3169281252668872081673844430177,4437086614293784211702045218146,4437010451524426632295009490275,4437086614293820249297304687972,3723878398533908730527935632741,3723878398533872701730916668774,3723878398533908756916214699367,5070913132336882697304813868392,5070913132336882697309109884265,4952064843050818288247934424426,3723869935610413541557664486763,3763492480381300689683561190764,3723878398533908756920510715245,3644650234838872628229737813358,4912455596463784758257938601327,29856974740725743914825768683083120,3307908780684068547398021354865,3307908780684086572792720856434,2753282622960706511864854680947,4991683760158784831759117456756,3723878398533908756920509666677,3248480404358026903089242707318,3248480404358026903088705836407,3446574989898129970780940670328,5031297842006212819711761978745,4991675297235325671585865274746,4991683760158820886948710454651,3565412400770423373424913290620,215350837716757361802056450171237143933,4912455596463820795851050587518,4912437462133768681051288769919,4892646137688395506226247964032,4120135278462438794664872777089,4833217762395335503453115127170,4892646137836059539611007260035,4734189810446059357422129976708,3090043418600422826864725464453,4437086614293820240499064182150,4437086614293820249297305212295,4437086614293820249295157204360,3169281252668908119269104424329,3644650234838908665829293299082,3644650234838908665829292250507,3307908780684086572791647114636,3307908780684086572792722691469,2674006099871630507778622297486,3248480404358026903089244673423,3248461060364195340917863093648,3248480403177309174984658392465,3248480404357900795702069695890,25962603507745050016945417319617940,3644649025913053013600563107221,40242687689799242252902669551703446,281816538773338265745710202053815702935,36348613544294680262278551577204120,3169272794910591342927906903449,25962722379003041012127721604519322,29856964829951874714095794441852315,3307929330356966659838521578908,34401264525766285732600836907079069,29858083935000943687647064321693086,40891873368057206489992163032307103,40891873368057206489992155247580576,244588337076039802588127547318951384481,29856964829951874786206165306414498,2532096083573410033867266017157526367965099561926928337424669274927829646793219394618633240470199847473939005906549806499,40891873363220765035519318435796388,2532091155165643748681788117767217487091504367102851871045218336887766716254308115047661486685290844495597255978192934309,181245115454917082018488752111769658049384592709030,265862475865004575045682733644121642408,30506011848043777960030392737830313,26611551472501989533895802172478890,35374939035030261663501614721930668,281815158995077412869040008558193939886,666177898356270481570795760824745706592881254722340288264632492125264295618924095693822730419987500547444046580749743,30506011845625926320801142173078960,297762730957926502660739688002582123954,372202987712335879953086845153663129011,36347989618887365047954577283880373,163707095676245912167820605346989001079831575926202,36347989610424589072672802137445819,30830976061325863755319075576911293,9926824247185045549778485217387284010311963580853685475632406525909019861493901400327729074703589464185836991,44708187049895504320097193165991813237470865055692562776534019103865266929699674629765508866300655921284132901987144669140419,29856974740725743986936152702031301,157130338340923956260304210153492876997173915686343,30506011840787713996911619969029576,233962301564917944548451073376853661129,29856974740725743986936147869996491,2814898823222011153470953464510555282019788,30830530399283615249872336041448910,244591987919657472651178308204752180687,163707095806914341065460975316924850280854010992083,36348613544294680244246560344675796,3961659608259324773984574412245,36348613544293942338457013966607831,37240900967143111301280301044536792,372204367015233805325378681560091399643,1256565432829983315824511444883675718274808695639689654254920689891943974407483405603007442901165436114397,233962301564917945138945061923259389406,233962301564917944991317059540984763871,32453885830526723783090145503745505,41216391921715633288841700593538531,281816538684205374434173162794622653925,37159860451945310204367207345001959,11280538137644487117459915507465246349910508161107757503976,1238647474892560882140051906639128164049835531661812457975720777084233639438042118039960422954992579188203,233962301564951795799655930503409702381,2308629786381926529147720057935600102413806,233962301564954213651331188558778078703,372204042546194121397460360335843202545,305742966938750860027394045231904462323,29856974723799896564089489206973941,5031294214637899650934769096183,353595011675925481313622101479824365048,904925508308141388062141048332631004957333140835078355724929840332826272371539761414143548953506337068537,1644360053834124907877494536832538210932218,36348613616830967308897256181634556,36348613616830967416983647238526462,24502874215657620054023736814540287]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13664108346438304355618991192446786263022099047419893954905287870702434408548035216049440025095857545571290833975384545046235637689582155936819952104640946777887177973840893986368517602182450605748585787246224876543173563861152208673925618950887097427242987817598202870048518520473694609137282111583019045958557913313137245634911732360869004032939140442244037283841022540173521581197741784286638611719687969662770052993866169078842103091658463488631818677270296709456111642713468989211476961700816056804930800210376539877972873278212782886554288069554650424560030543597546351691633028878450393759263765902008663018487814900224354159122204649940789145258419040692508571148113993531841537052428213166847847745682989799496682167109589793222646775853675241634294476431724008181311888831228085453114676679507009812255769750194343007715140630128616030938475223090935364682728598549896274559203209999358450562801600625018712970257432269823080497357071996655258448881897622093845575828740622908240942977739447527878944370695661677156741177842660620070614794351925643693553215954260869681776783612230764415396146640073052702930690080955394392874362294435471713332319215192474677313043237075691018633981181315760203160442237311575373554679809915759871292490095934005743435028045938370592202661686518173322554693638894560682174360658190970018650555105814669245991798916393364318724544081018795338111662537512707564467333254093935745154502245032762669171341686857991952801108264762877989129482190752121923192772492635135727005982721255312738436891871776059812311558958477574141120383146166293031660981739728495416404347174750513688251044629234237842685478782411936393218194782865822730953594144422224574744293338682625016290238294555626741969869206982105089575878153611123648160623276010567004869060871625995742344318370194408053080652837130993965964132139235225913946061571544734889145295638820694394573509511444247939972277530733815538838976885994407367079553691023745051998177153461843056294978392913537355995602941508264667400922022908396803648676814355062696394356304102854568487895146830398074591812795709589277135254221165621688391757883827474371157472905909601081819643470970189062117498263596939573915229574555433095770004643207167784238335870683090539194256024098284507957450815804987780054156528943711098678530659798219274726556800533495884609687017183681995692941815577806791416168879569870817039484432499021223801866623463459858213522359867817686526655070800243300327549304037627335426624881100274759898215542038779946857369730619331802376583425728313508073830441124188268161967424795951739811671380288322074905171441803096794626310645923916797041685064628172514447724009759306019760113977572651871662176005381976359822016022314756607059817789675057671259889641235086111605821250303315050994632305050493990536405694420340038679051383003721712238749163226061408784641717582374362080718474523509431212390768165587131018496683709211648402800829631251971676430650637498128585083452712442871380169698494218147225290583208521230001526093412313933122695649052563407199808124818353902398786572401692314940419571724717789872622726297147428930229450530335330191841074763940773488650548134181142348273280915734033723450119919766827933417501095890353074124314696893861212384702054841620143492690806873836417060935983969155663448823287749711756182553559523781253731467437732100716552873104540569386186207312579507670164572317050293932081519968576170353872210996855916243521882614324754193242154897996095955901879409517701305573167866377151106743286158971267740676738465139644246833876728446217847529966032701198435473229661823973538779332845739178548662633518581589536608732357515191713992916842259796236937968911676536971513804304658074090031572736872682568775318309949268184572598855402291910254180958892690419814684952753696521476839680590429226024123409230657019368614847973706056978398755116999541876001188852504973545130212489389672768616249459909058217544905962331812689505368036241460260865938803392171566325245132405922813145863499792083142781325053321355581051080900644310818762763418639686378504865281410370955166983768565091374873811994582944551141066884959901283328622842460260908298970813144669976762686377201267379789)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [46826839702944776074259020208796829101930893521090981702463574285910283778,36348613544294680244259755021211139,30506011840789780032247875438810628,45191318289781158529746954191279623,37322139518890043049210806425490953,25962752021863252519134941309998603,36348613544294532688325962169226765,34401432955729326045929113350575631,337644682622688423272516633379289798160,27098388734991847698855393933858330,4912455596463820727671933408797,36348613611995263976402144514283039,3248480403915305045320213468705,348928272010818129802198241841128773155,253903155380974455616898176337311634981,30830520495764334128664042811561510,40242806545342526317202417183528488,26611393006504373730557868005103145,3248480404358008888690196354603,88431287059663199562113333663126607758584455468588,5476929649892202222477537252909,99064256046,5358087406120805716087221327408,19148842992262549350840910433326641,245263012109722632767888566563999061557,446096283949101959950210616,359575808550021545641751071300835677753,8438462950027488275032746026440251,52093929536524157818431,244591987919657471765212080543328802368,9927160216279110992074003200939140523168239768858062135063283346066922675426155601156683755223297404512572993,138253991962742876746046859520825103939,19148843016445345784024781799429702,29856945013238511299404877673174602,28559851264039846780347651235780172,289791500574969112473386972039515608653,2814900155290158316873581431276759979202126,343615741612568149783125404800753407567,26611551483382321910427464744834644,3971604240612295381216374363734,28559851264043978941085557385893465,40242836255903469112283620210808411,337644682622696886934710375181049501279,3836087548218650282393803440915119821295818337,25962128096455789640779783964759651,285803329829580036330057194135986017893,36347989618887069809970807240136295,40891873368057206489989958640244331,676054403464321915237341582427666325559431268769077574584154176156419461499531520969226670901969841009199011016021620,289786957275600186021736869247859725942,36348583901434321181318742463747704,204715715923878005484186006542571312761,212686865177196978851373818865549481596,200727545634048443732645679314963469950,29856964834787577434037588602558079,3644650234838908665820970751617,25962752096817538850997489246410371,30506011840789780536655439535543940,10794834846150292915268020629002363708123715205,30506011845625926320801133582128775,281816538773349146078086733716388058760,22717804237470210811408947867817609,354244615769565360657607717522465986187,36348613544293647100473243922863757,3723877189608053087101741962895,29856964829951874786206165037913746,16415090826825700055800632573809323406120720019,1377018814961397298710094143134070100016189727008233109,11280538132163766671033091220603819863560642821651993859735,3644650234838872628229469378204,353584951580955029456525739244800513694,25962752089563983933305310782461600,186104251956814728986137381747525162657,12163153803728328577565910284213938512085850501961129137828,40242836246231619959664587495085733,22717804197571231167230731606038183,305741506674584039602324779197553579689,32453885800303577860326058170488493,29856974740725743986867969826723502,350936555684355638941192705867319154352,25962742176372263093350481607530161,36348613611995264102518327780742834,354245183993957794326849152608494524084,24502874167286566609022247913330358,85508105368150102447628187303475393256966192436920,372202663164052316589805480618274985658,289791906767859638938543304787067803324,40242836246230733993472114470327997,25962742176372263093370273354127038,212690516010915964745421141548668556992,36348583891762914624417102766184132,37321971167507476194809173950994118,1341088528850547207576482719799430839476078809672062665,10055260169681056921915014919600821105113060355772273830734200101212914216670500603437183286219290512244414155,11280538133259982205459231384879482356524236259778277807820,212690516010925636152086164764332398285,3307908780684068547398826661583,29856974723800044570455812831876817,353583896776796470836774495817057769171,212690515951494842859830994535776786132,289791500574969112473224703885473126102,20908427126314014056412224558372381876460288532011400349079857339985936716568837173669813834798435578964388059878863424526039,281816538684202956582497904731738085080,10691527065739337668168565762784531091430911583823256098522,281811994919364948582176132473665361628,265862476172014913714006429475520648926,34401432877147376757435356195067616,233962301564917944991317048532981880547,455767690506018993347860198,2703702151933648721566110947047,119486948828111666741996337134851976894393114406969065242138034652398876851384430452652079296658609898,213358294589640321828791837823978444526,951960147893801943188699294726367296450264907212185695735757763281218565994228191035417107795055762544368,162184233775764140360870569237741704946,25962752021863400039028937999554291,25962752021862366931282220647487220,30506011840789780320504644432991989,29856964820279730161315023364265719,233962301555033768375573541551139198712,29856964820279139865504664390113017,4437082995780556760637812774674,28234342353513698030934110197618459,253903155390880393044860584262595712814,4660955911744899035612834056884492751850119738828033636367785164787584073401880543901799228203317777100511054,186104252313359598467265745456709965647,29856964829951874587979611712690001,233962301564917944548451073376585029458,2177924134394696958790757577728824579725139,36347989616469661018706706166716244,29857420400348812579478538015905621,9024387417154507341956026761816018508576251370001918859095,2430960849251397400700777891566217050720953345262161787882689596080808205312169871,30506011845625926320768148233295780,40891804034951787901631408023181221,30506011840789485172573072236779430,233962301564954213651187057966533351335,233962301564951795799818071074105235369,2177945402286097666895687446139895498151850,30506011848043777960050183677712299,281815159004980933183323050765439997868,30506011848043778122126993704916910,568963797081644048095751630451240718672417626653690615412496393539455530597736538557657839281418969618352,30506011845625926320820924791429041,3723877189607710771739761481650,1125555034958903081459006427133241683011721240740108213,36348613544294975410161736666748855,28559851261621995177147189905332153,26286993318060046896767398479763386,981873342138933371907235151074264588857644951395211195,309093158589556121665257338594631040904724654187359847539699504014619960480262221075153990073888042540966461911406524,20742890757895561942484548825055174340754618948559011038278512808409042991389386028650158490734323522833010252084039257757630,904040344814216246511890287541567807235314452946687935,28272936906372474260920089850198946779938081485140891997282063081158776822,233962301564954213651349200745378912247,233962301564954213651349202946281674744,170157735818306492290426199599227475961,36031625721253419293084572189515768342862040624480556807555670950056859115969764097362000241308918228205256218377975390345212,40242836246230291289564971470723070,1916619174420104947247400488936108423157759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23141738689472296400611442540218558619475687523530627947955407359806368291743294026493816234150556309604273140048088675514546625130036702869757598645079458897627459989241357804339700223419676632030642935306837939644855621067194679455516824273386919848230360704272508304489591753843714371180582827486047899486409144045627055271867642531467917400450960460563194081265368798484428246026119103191538464464858763742434266500943962218782990330520581984838578570420084724360736163466090909390685859488126847795072892957578939765720594332358241506226245921856175222330672256090649473896635475805799079777309733713048846318322540770184053204475204294870744230292790507712621897270858341229431606582755887442743111684772745915792374775227369280279770597520911465523529514842885030148109011665898423443828345903353410865669275480998892512321002976505492336712733046344073115953568586470102291971856005588784525247251884900800441129198981292347996802332588626207258381358716720954496079571306129526298276722142694385118641518379477348376016435355564964326094386170641214943271746139378012449055858601194999635554697010672806785683866179757254494745674060331091618651811178693286940571463635539139585923566760715429242776989375278587158623493092779907418531617627013497285691425925062340338830599113430089760147939942579398192861674528274467163657306346676671320166957968400515051127044923304785629253934410564220943177118919001930730281766309998482229284428777922696576098691639981444009273334546517338583650399052551545803770512503852930270350258862408037680816706464257682195071805151668405448501725073822267337396198920257594685098360506925647052173034212165463350334495119249964296649841030515866641992959577631207927186591523767914030681916323648634696684706793714666230101204727259268270795329873887492186485656810329394725548208946690407416656660641369657990154442430379723931905410437823719341298897820380004275809940126848115540126802853966190129046433373471640433211115310028041207268692348875352910718897893288384535264442535978857996280683370303162096474077150200576672021868542203312922516914006806268426673490085317882562873859188101310653384655819330448962517319199269200573164889388902650898481404970304123649817687687891355650397397638214227916291427808818683814642461769241057610553614189225397659134126941457465782918673964221970415423783280751901644180781910371942153098836589143089637178426947275743323168660614113005456042763929568117972370098087380097598961304129775762769618802015499183926572578785143661569673614761632354225927427341116673125148787593743663894722380142223533123281145339123945744505903127720815262693019100355049194444903273989937585535359995923973924992193930234385665808635871053363090582827302754319671168561465865298129262184730191906473697585366313097507344380700812574138848101932052774480650237844380853162976136441552312469590078736676366842215134567291765368869376120421321953213233582395331801296984186266946062314887386455023953050565982190598504530850397321469232733399399793783701918232997408597390004184901042310881422775711362832360043087421775976053239559218049733371159038000787882585028827525315398002905427573293954964791661499826882174625383802828531658372009431609546731361402537143481608235298250163204092944430613766916878169911803847279498524191874583628903872085019247880408313185203314598885720964926902336622844696862942041839833252997486562187722455999530137210274299373040026024004765658595877653482773362650733748057)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [233962301564954217193286192484198160395,904040344814216246511890287541567807235314452946589715,134472424053356799471116692638978624781721787176993,4912455596463658604682418624546,2177923469780758495919401224712934495098917,25962603507745050016945417319389222,2896650335486922270927977336381814061733927,25962722379007763540757770020624426,281815889647099267244372945263656179755,30506011840787713996911622384949292,30830530399281401352353118770599982,25962722349988821341376621411342383,4912447133983083493446827644977,1644360053834293272560606662344696660432946,265862475835275876673440246468148992052,289792231296310772607553017854593472565,212690516010925636151978058582066206774,30505942510100885079679265815664695,3723874771756197643273661880378,169927248585671659178728648871882831367039992265605987169220356813227487641782398805016465078758117674704624200551260458303690813,35374939035030261663501588951111742,244591987909763624186083874248580307007,2003795266946496588838275863450103894022213,8478221253777206660734779720158179467026399753161069600220836838881294627513280770937873687451722,28559851265248772599962280142051404,351586728002387962581041538487933835342,324351753498975302830003808327808686161,30505942506474107620828778805762132,10128652125392739210284074572068438954559913231928169825488081132301471046314218515184589006846753805240440918,36348613616830967290882857672153185,186104251956814728838563429157848750185,199140794345482287699605245233434311203093951682668,133427140720,566442021587270072847397447795489658517943411548516563220726078197497557605016859732301118352853372149373181387937909,60669120550673362361612728829531975455426396494750276110096502,4536115777825355249546074101879,54455112777958980425848,27422946905149826026989546490665082,37159692092101738334143883918809211,484814970777868088527394940,23853123972658047144816119916894333,21905457970150020451226353882208382,36672854840491326993900825301063807,4912437462133696564074226686081,3644650234838854561045811730562,4437086614293694133112160032899,44867007691916920606535989697026181,4437010451524300507314308257926,3644649027684030448490648082567,4437086614293658086721343985800,25963197755239945819309065552828553,4437082994599965161911707768970,5159836853209985630387390552203,3644649025913052998207131883660,32453915507237153225034192329906317,3644649025913053013605127526542,5318301638800411886760642353296,5397655544949697129464526444689,5556111869978225804651614345362,5516497788721093635854842370195,5437269626206829298261298419861,5278658539781617894542712936599,4991680133381109777699910097048,3248480405686318590380841638041,29856974740725743986867969558223004,28559851264042208053658877703493789,3723877189607998975727633209502,3723874771756197669658719721631,3723877189607836898917606004896,34400957528725801118401359754041505,281816538684205374286563181407927277730,29856964820279730161315023095765155,265862475855098636879760462186579237028,19983776343617473274591194992452153018038884517,19983776327666737325172204517606521071232882854,35374988619123491063346348387080359,2003795266946496588842850655980383863052456,265862476172011286936547585587996530857,163707095806951563424863613256323665909027014187180,1377018814961397311337922372282001047773227418799970477,11280538132163766671033091220603794473461703446645128140975,1484759985806680734566151157740958848232116842340292784,1377018815095212671564847581162046185396555404418619569,5568291553706675194336338101032273056313912803693412506378859917764805151633122080412610054503210443809610137994265172146,5457542364489197304699364400145484516895022342334973150588622509602548215001194763823091571599583528698639315883921053875,523345927003211431551379846958696859922093749840066237237136733239357225883956435794309523210574090644963488919263412,14585809183119099944091348974870693179455986718971977418757703264861662189605452514112558204524726,14185311613883929303642282404963902157967979621030105024392632963394995991021582410983252813224119,55635704398676391729336,330041766593454182076881081,26773830569670458128924066040617146,43893452080509369971880380652951739,44461359499843887198057044671305916,45110396607160740651623356712458429,3169280052007283877461758482622,5546251880586926886283386460351,28559851247114885305709853414299840,82526172297890858793633035771744836216883387542145939284879617575437050771009040232912230681262456666090916878529,10794834846150292915268020629002363706244438210,16772077008469367557939073700137227937635113155,218001829662719371528303426259027859652,212690516010896621932307325074059073733,244588337076039802588686061849445570758,388070205934956382462777545,27098557094836009810795287969994956,26611551472500956498200064340236493,265865153430275555696502343447651555536,30506011840789337598651277476894930,37402674907395443577681513712720086,5279133646005376947520297605337,568964344695332614483096797195926945834598431766180627705973478780076455823875226589916307132486655744218,186104251986503528821133269484504783067,186104252313359593744520944820638882013,41945746405877330293529838218582238,281815159450642974103518793608595773664,26611551490636024402067829469485281,233962301564951795799818077685403883746,244591987919674398055284646012853328099,41948588736767976602444545603508453,194750936535881156862761511874672274102826211317993,186104252313341461628114156462893439211,3723878398533908756912188168429,7405898504718059491449995953462544420520416385173939132654,20562811661017478348625540043866176168556402939,69453588510942877268459195573573363357303748441444566783282136280457861793225579799478635051841296636,126048701104336873266728650308044536216213070339748554669498200430475085772325067348290247372170664199,15745153757304405338360521699106585456322648332,43162691002646103399053719096465679,289786876145961771415217476801295685904,3061330624213517368621284167005200890494001274944026628769827401173407236230302474440230284689628337890104361224503127631026645965073,8458985132951633361110843628684240846535317579154954475696724504184651542692029233321409992207241863724800283,42273107290426403329227701624084766,9991675835614252638611677436961386096025934115,8458985135139418086730886501292447334263257778201206588405013633721665528051157541680109447703768802655803687,567673334280887241798514036463275628882033215821624174441329926195020611536373342361780451584154821066782929133771052,244591987919657472651088220817162934573,2510123466684642972023163642691021133257011,43567457716127399983701145887611188,8478221253777206505101165086333056730793551711834315038392474922062169314351905583179380115970357,492563259969010265800941526952485049224620166824416164441743529102340958289222204934666168370429238417648753024964918,1032590958879323496915391418614800699983307834252905321655843464840619981007720617797275358721781885638968,1032590958879323496915391418614800699983307834252905321655843464840619981007720617797275358721781885639008,306417559684074933985653222376945260900,126048701002461200445486167231794349155564748093337611305227961426834744288911420492613962309418162543,567673334280914119557007640093208214148526234820761169633353455270016697078206489040669242330942915367290325869074822,567673334280934280540663578196647059268103238998690677470948752353792882470233557453698141589775666352475523369769419,4650439057438267796729819508823255347455269631593915653779118067671558234647749805799001826138180626562424197678394513880,171568601380915832210280754725633895526098941105151992600793242855821414989941755905599890984894477519793711000238396687842894853004001909247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1718250961856207350420473309588610100435137562637919755498190687739451805201155212291342308633703646912867733845333220001904810946251206021820128246157125769619403736089048715202385972597480186638199808850239690931723892242097764196738990733564831839995340210144202256682597173027885598365477877101484709442388340944406037456751921898751180128072025374927666336790382832105522852605562995462479851046908781468776261750669024397686885426128856551602755462837101683312452076791281438280493104472296996652482495095903096921990013325624597367407741423174081277142106456743440367746824652810064164229939299110757067783166777453835165974574633311244080788827137517364571317919522548073127288794156443221120074852294328963403632412353277438898959245677809919420178072618322414674790917112679580301014059686451719833037655514851331737878983224835582104723195675423904127695733951927133572264550512085057940643473398078499426626695427579868433623305153330868394797000071113378188751475807492195917579034707769411514822250463004646799082356960197111927297692144301229507456043350787932582009887527906567815537280183734595485582869176696168340856154115477937494257651950298984731729848329152029566879342119133420354089022078169442806485673828259787097945849609321653808888236824661995842496215642849442155873155133726412921055362967538702603534643215244118547112345185300669773771128815705514111694029567241620249901203999515195170438758230794823206524201597733288504040041686868610257002222971669142190988271216075195873463635667199428029221669369881418428693210686144114226377069136943716487449796158092643835294970164113305405422321241100666040305315663117478995081088015634111062281523296474859293371150606257608743999252482013877972137349751374994858269268032285061052484385006285325520966646247028083828478508032277045740835062700462886020253556608121070385644003323931094632646866146572317105389541370164624984163518780361674610538924870558448783130870990813567085213993023333474472050894864182715321653518437763475643121276931919164108669012061206438439526211637564253592413749266747789460879368739948292483778993277472401346994296000577458619555651324551329280757244386395151808696362482441545221772918258527709375237513343282407666684945265670911504521584914339029979112895743742223525112096269325416621594848723550424349011685282794791139577414432800290765690906662988364324128436959186679184869938948474745765448501580495900238812274697854679852258977496661017001958335469423022287572736799213551800697414764088411584136855885360585257257274836025471707505934676567867991294968188857550284192506100098452913990704374557052604956602836449690300333677476059629678924894815374527026018402723484101451567292939088741743236523593700794974821731981639381457325403787022898393550003691609820761094535571848080341453854515547804891579536336139121510427114156600047652752660026947615370551502171780302533065523171445819312797815719854252601609397953206519884465218040633654456453261451263850194125005409755526761959226806390781513013564182013285002880618112344581232800672695730379756729745370567549495143647362731542249034559441970511266337719681852918353527239920097978547914184345301354075987475668510745311780581198459602904903882412292006302639817151700736907845471987388333146359093902704025625141899454752969422208524912231673479260687260212230937867078155011369251715120727125257467357528555933404847129616914029431108621890623154355250134189872776936)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69296061313588149359986279216922361921583190127728711425022318971999641887795357879765121179052523742890616265369,40242806545342526425350395924060826,69296061313590883423392257981827827549367087154435402886810935487545174101053370321014120398956553134361895082701,2510080932200173278900439262844492977543925,126048701059518101319444072789515696038834814874805034460384385200559000704510107182589164345436478203,568963797081644052571903591749039020909898967973763953663537805003923484425988858693891294699477734595540,69296061313584868383607670466708413735080614073719841305428118617927793850314241585903873718075771729488084311030,312091136472121262265189731762476227384027850685652703663020363040342180270437009501910185131599445507698616379470284321861475327]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16254424367601175477307927200401403275483945808945620120441110862318737343782576733063083712608617296711214533402081463024602309532923953575971367128264042260581497547721495538608377809632946964884837992366703781477847065952441077042462678562512871132999651626711778568138507073170447805186754631876946761734411477041967349696806999018356464646936610128745920108566632540469301424566909785753122502452978018460405513974503266162029734569412218171531818985842541170667811391921696157566116639675731487931233747257852552158005578761915685928225760188143656454182460700822489794574957639747905919379950616016095474270213341179951713166399863892835411973003271246950126029074640036906283456336166641429528226158263796877651499109073971097122668156662804025978737503432430213846567267092654665202784188421546243355245233981924972550471869397814513259986989614301133534033090838699656215666872939211818338490113866487289096896072382102998861264030880341021200461913709558395705683676363346901948501935043862911776785349922165275129187028301680857642015909329226470001253693392278457545992707481969677054364113628215319312440664011466332958573168836173021997834997487366699588764409081382122383177494808201486644318026693224266187082539239323526257492245340713956434549560893823041664781631244854530211566369742245973285678806815637579806004747341150134299823307465063514185945459661499248287850960118912736969103057779296661221504979049874956542459130478510997774892186444094957718422407640483046440013605298524718421425192735912578995364918897906263961113362432785513791953693725513858424722601212772397899321231529568116637203313124404564969516252924902946808886043878105056024936189635179043087617862471855248126335531462502497579398197843379345938816451993820761327321584533713687080211125311883314754934523885864817102852647346401527251420265150425264943831989168321129870682257926119305269989216003659199644680947810316844656749583831672322883428180191022369756853916799338401158984937253686964241746669492009576649517222594837525408671652574201458822283216945937184374651061890000018876100026421488462263676869481299321687564430598503178965260492835210323399089832196643735201728316732146705105939733707203926123875405122154494093993647580065259328131390658857383715238666056646355669372821548780895273278586746241260787916059393575731402327085382413611867028804031786730482573194645013662674452519722335053652329485635324399165747163937572260777803203095131000196035707500248503737399715683169182429770802427883310782058140849901664646992258157200888846051012589000325133065911944118677255917278911106599449289745590755834495625503258549775900061304644000408814768248353847561535054271955089881835334724543184536296816717556875872)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [218001829662727834747757170540064906287,186104251986504738042100789293032381489,568963797081644056551825290220595381408465383419203409475723985170296522518126734335309542419919064865842,568964344695332614483096841660089212964017474417438871042130094435750567429851817741628566171128437480499,568963797081644056551460817473445022715381568688930065203764436556820229863208809244356613634443981691956,69453588567986350900775366885500665014810413441725825165986921528741218044667277595847495671836384309,69453655358321942955905163455297896581501557997271516684704707386514271476121334236131418013069548598,69453588567981377486174899967249187246022763323011582715214167705149718346063053307207496995638418487,69453588510942877268414731411306233938261097183201230626666480606346255816634428087219596410059562040,566442021587270072847397496687337029964068201844145378534682868473341742492270961304314686719363523451529330042674233,568963797081644055556450242459500336813741017825072504124559754918166349306768365642484694223497391053882,568963797348654659749038191724328871535976729153481078731784100765788954329561842118660828059271629970491,69453588510942875689788744387240400738660775672398540186204696787137745443363592505141375696986774588,566442021587270072847397496684353090545609481991213085045801943432739005587486874999671902858004566469454129789475901,566442021587270072847397496687337394214485494168346175933790397883136737943553283580474921434190349496082806019267646,69453588551686084504208199902215856449550213586593274367453052741912570738017081921764701755364940863,568963797081644046604024754831599315045311990211913872458063995435750875140421135975977330549077228198976,568963797148405875130845639248054123611032657439094019902562858453097243358233097237089359045799531060289,9101171472046152706334875215644284243295929743564102262022556744501303859136605911426565165111923951104760898,60127351070439651250986942720037883296788764726172130778799688909697348541576008387963921461948106759777305500739,8440643870641012066172187882466635402900861093271171006351268618590497551368246227255380411992933486526274628,8440643871188158495342303505752724488110667190620261493615633928589635149203355702788852332508246428311166021,7339764534965310481201230039729758904499062244924093623101942675595949773416806384853909368018464571432377414,76360477407054610804178405997418185552728527451042222331365926544113144332082965834787755874952870220965335342151,9101175952356189843936488241794283174958789415325591831837612534034875579496788348268021878723764460882304072,4660951428153585313262494194721451624222311688277133511484132672248746386090896347587192751670109043434265673,38015338324652964802214218438856431799374918979577064289881576229576236819094720305325609272075434549429235682895490066226250,84176427118041242914271680623813355068717859612139933636943255010560081299098543389096242360577507937614706580555,311421651555557087659738877451111889300481822896877359595920649383927860055435724405490278678598363631531557584145357345612995660,60127351070435823461927139709055488573520698913927767612069212227219783043312784650921458814675545899266931661901,566442021587267833102655318883127140314219335994235385454216104408431000830520921685403936868933990322384097725979726,610769579226742023794714765271555537321355511969269106730127358845629678635613592350061747814948459676360024644983887,38015338324652964857262664712102503686455735351388287757555379260609453087866652428813685881941430265000442712525049757768784,671103600546442908255013696947375503880088055467387701802289496277232301987814813622878185497908057976753709809998929,4287251065624110573452829154729419700730058789945964667772777812989804462929981468110232619274821088499055816911192923218,492563259969041623048085034764042552576835215639960267515999353056184980951650334200918215614390135729586483879287891,26286993318060046896767403043167320,337644682622688423272246417401647570009,3061330624213517368621284258772030942766444208041638685207719203682814748502251623576672058082226466712712075947887044880658575465562,1032591779732478683942670680086440052614817232992026135281599556639067170130587447164319100757614906154083,354251593780151451666852537946102471780,281815159004974887521045105129060310118,306421453807673960557852042707374185576,4437010450491282843585693621353,676028851320972059632882183835232688884361867145043834310956521529554386527420260672119675092598287204645508804582506,5659071313056726952655972937253041886836456128031745374893905356734395463050971609525502418168470364770242120866555567215,1032590958612259932274034932524961766245235129552489892200867329589875722640358848512568305399605529943207,212690516010925636151815924593944468648,1595471651057511637145781069908116348316134054427729065,107073551523472884411734241535677426216893965521091848143215793,245260739519215224701686715597324065974,30830530399284353119661683441016120,30830500683885788332508126117272890,1032590958879323501391300546302880479381748067574292882559948822016749437971896409835710831834582265437600,69298171339037375328397548321704925436614732233931712288541104740132732584272433937279667739310185792662497500600,84329853001454326319090424264129815840975649122637548386804649307587535380488392556983602092232395972445752335801,69298171339037375328397548321704925436614732233931712288541104740132732584272433937329185340881601003658462469571,4650521555840157111830386408254724089255918685883891658893052756322852541446218910947705376574793711258865300211555737057,1405536506096548457426180235467282181371758320571313992091349934482561520549343836819945927526667992751608121604067801482680069528818414702927359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1799766472605763605751401378053958524279075894948488769072237033475971823366485002459866561864626290933347077399452582739266603061723181920814832785630085922781712110572803305735536150246005599941028906114966840091448184910487424978711189117782275024928910899711239654075286695404135044385327811190310878862328196459099822542928682872304583597666962854195596615425560869977635584056863789892373295278062367074255323848453907030629124922590084413633908361574799218388158078406724689113803150459239710026263764134552199731889146073022616366950952618703433530084001787738228121270253244682565194644956391209574241771650502264002627114533091573450709197201939530613991154337634852336345178477291046782028621291415857082571450652630317641843208708342432390262754449518084858255260830064664003492033535167781594445695676531533543854922453938151206998165348102399975513029220781232897249653460679600335756411213676196405312509003752031856442255488615003125906206394996779500497543160004042839178932192693574935798457979724775774183043751826857860667556314196709052483954751475992853987493330462617403183395627936746989183822268091459968269027285339940810493278341503479011700219061354783970296130189256205668156321521595364200855680649623168734816513224065311164880060540793218904418162274626909028625668821164725455638859571670428185656312336334825008455602613665923993981746098455690469593505119623754065590976829838450721227546579171051981479893576351752622111661736958772833708380205324863830454548920714239042484134726716809325019169044139262837885786423028304335812631203763308591465842527672070656686469686607981474340059999526818560048751755314812258801364875614866582630648494817628155225544156499814221601547157661378973686951925831941459085561577566875313869864794821816532476803842761399418660432214085026072572696344429117612912632905768760776494942002962445924235019757511323212016073103685979093200256095241579792752045554046397250275765242367335758707696799010030284662269914649329478972713647076875854957576539401417155105441636003368167887040014313813066427347191377243222886943090274974692250475239405115230505606071396167558139927268793453126943880377054318062361012459609352170103173762187773444337737679662231173988045929340760044069124137761495458540393927421216446813130651101264989370218925260988799546102341867874655323110693180763393270493741973422052146622366065015710287936066940019875683055524339138663399849060000832288920966742302863525870550945239050206258230150901311231110639904830653397866042390197263543579604846631524775470425120957340414397970756438454471326347175732987203399155715366181611286858235243970798311890764508573889454425175703102073128892136984201239519554485543292843280894777677817487855920453926577954586937493048344292373671403489095352465055338434471320307853683651770019569915150304828755865413523183461487989402811255356089749417776966248474528990764030819298277910285655793497538756700971607520282991881765849866481896859540365263326903948681027526468)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3169272794910591327533938548276,27422996422752135257797150006943344,74556833401701907201503267245062753938941500534076693264943966926256023901102353249319840796853297422314672561886,27098557106927481724387198891400927,30912610779272366369140161559666401,3941850151993125098955074543533,26773998929515800940641452321513397,1032591779732478683942670680086440052614817232992026135285984061551059878885198501662467949816582703783866,904925508308141388062141048328107876471500476951467713766297240040976581357710201616041736207971918618555,690830155787969845215352563058123317501995318855584032805943580173726935058663382816626427640266471125797484559409085,8458991859568632265088146250240995222244974410186630509716150570664263062880359911751349681495440213009342405,690830155787969847676009628439011732421060324362908068828259189928590926037655315027823551739564384752249808710344646,8458991859568932638265072628162042852434078312142340028859208396973348615244996965981777131401774709763842015,1710426398573392119795293002793293114667264572506072404972430677984387504032308699860267675186885698582917268224068044594265605363717942397739007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 543427001422881306239597224946680414201930862232697214726655130976823120122093724927635834860960084277767514719018641178791252132432723936394262357292898579394657149204431689377619247257828068926139503866554813676269218754098101143266115829260691182651616071542866815730180529840291279957818101983227741257491050564256665114568932288252921505753217865976621225971796121941329929590437086343457380300941137817277346525992313542335520514122124778279921825178029416107077545010664131232269715039450655826029985933384763458757379292128202012094363325735248386729310755712655605195053828317869625293464915718530297632667115283296073722807616019789579690934907614560465906613870923335444967777601505098274922233088390890461101444453616960801069862473541537953698107352186789785963955763026405242157165721876965181505664863418482174554833726823642338485841800459314308720822352958405688668896802511674291915504578055677309075554851118591537957207567452095980363279948239767072793998543613554317879535028567226937195835971298744363403970648052049532153177953574189768765111768200160844120857857956835719168674204687174538842636640058048038140646222796148237806557571336118810842269954130942810845645759958372127730147423243812215705031906793163564712505032795001430712941141994642705795993616753727915741709945241153914494807971061211907618359301348438609864637278595012190735522022028768277258630360886203092120833800480116593902201263004398744469036437326929544194351572882248934969294228357628736326401265841846388388465321908484112907141553560143813019442255933623053825039042393930952528988876901136603192807852742555749759149442538465863921723336762770679008092195167279924506762994041860393231572568085732505257093269065393986497243765474610431535142682125658417006553650253623159744580480429644534428902744595910863838971582178447509532067321308496648946478427455557316603640438187660762509267243535971433130365156835439514055688943186495652126114019578786587259250734936230385572354269169239949711473411512562567766008830437763484456457883980348100856042270278249370553411941143402728459755303471464590472792163092739531539316787687196545489803653153547102981089120180578120761110066004956396116264511574056939965860659672174324243547029954624639832803397834554694309553521663799313661506559459698324276501370659038656415397665183095849440523910732495038129172092693038874267035184816849569917052962581625574632297077355686402415174603814044070541998591149133948917355607998572142867857665853409203253064682334413768311089100550008316329583325130856612078652357632937849239652446088664678637459429689364199081227951049919982484553887500041164856601016696527066523781113061947428085086158170437426463084630385633732520620435587682311732469096113677706026948861568343729503397402436568916362494358479486244657862483147723331183220162911319759957277045485368360770740080)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [94768701468,25962742118342052648240021454495803,3169280052597579674625787306045,186104251986525289929022537142123077698,2552298231388911267206907158009043582650016771189937329940054319534062474147116753628583207024580922506596557894877519939,73348596419527750459465,3644646608061215570974169538637,312791155502564727900130147739320892802330915436686286597001309923796088786593326866767371327158786276589791405514830,312791155502564727900530669752987779456613017227941338531027249639358685172193404801919429778318253539759570997583951,312791155502564727900530645308556063442779982006593077618489317021737961180958397168234037525742656379719096796815440,312791155502564727900530669755971718875071737080873632019908174679961422076977491106562213639677210521834771250782289,4660951429520617016254363688595134623759836216495890406946321585122241434600518104777822598520504363016888402,4660955911744164777841549648236920662491385700245162076626941098057442899817341674979795459964123464847171667,37848016598387609428690755355418699707594417200285130868903946632428118071852403730265471318472054314934202012851926829473876,37848016598387609428690755355418699710081033382334064079680857871756151483628067993152993074875856922193071878354649976250453,88431287059663199562053905286800548102070016778328,1113221769330701625568276017166724192639748865265420150331179372432770634527756424277241731061130486947930,30587973412387928988779165713178717,29938936276056856999527197572898913,24989711411647997950219589423767652,1643333277851200350167818181110087466559919368892457062,40288013329350044786791,2308629782568823608051042648757317378777193,625545331550394435723434538452712693798327502452898780188788950472715881051536298143059994229625699213881547661320298,281815158995071367797147947480680505451,63885055905577609280951475050661378246874317852550375405840444939403212601690054020838854089265179578970837426287,2991094064390740015298436866162,951960147893899722408140172965796204614990389464525383818380157163377619802784836209818551545574774612084,190364379786527528689797573576860951731489330012277,36347989615260735199092076455141498,103857689066296004630471642159455290829407697806589199626084476,27098557114181036642074975015215229,30506001937269170889504483959414910,2836678226773098446245709926353118872805503,36347989616469513300632329734070401,289791500822561956476607513468725764226,204715715834702797636837746145348460676,3179183572912907672899575455881,26043871829302538359198280382488715,30506011848043778176200983613022348,9119512734356306709289657458092402970419391560225575135067970422314692781875073886779876676767362185846923405,89890825980938897882577792926749163330785217093777,25962722379003040868005932969009298,115709616275,2308629781919707270153823796044928323428500,44541984052677983956524303715147925,14986306752354270584540415544777484200943993816913849813122773566328328388189322617241863595827353,312791155502564727900530669746521970269601530403695236797351292096017803103373041469444233616646874999397195526021274,312791155502564727900130070320514507603386329167026521677343224714328575574558737370435991741257397625411672173813915,187094333300667557924928237494284873444558085038238,231295732262874978063462175850573242529,426767639664309891006308516,3307929332865723853856846684330,157130338095914005288192672682442951706350217076907,4446984094996231338632289558700,44461359549411616743750903688962221,45110396656728470197317215730114734,2416733410593332912086616514735,25963197755236404044468907309572272,9101175952356189843933504302375824455105857121836710906797009797130091493192145564406662921741689260629106865,10073608165444570019856343849992509952202068692380588831979588520741387458246448179772692568333642047404187826,29856964834787577992552119096746163,1219686991570862150468904830243320515010740,60127351070439651250986942720037883296788764726172131984125833721293311405474382755559280976381787468523754823861,9991414488785381249325662952131198711021707448,21156343299518893084113608095392382004052085756922240253431957972804362265486854198439280924694977969282857188898939393876154,16876708003264511321536722106851516,135891329296597223263106507013771121745032939577311139767959678526661893704545811630013167572376690877,296748150543383471765231676216579229824335124342558219860532805432042361823423,89206238223508029323171275007185723471667377885592487766495721968879344668807585444917606363051469477164395448456161765982432266766836102906652188057792,28559851264043388645262002928754882,83127399199074123706411010198573675282959299657596488613002516330163044359629713033930188205059394396493401628868,26611719850481367213785215750381765,8239196749039755614447193421979330059602954248043321019754283654945931930591611485250324825663042198526566601,980554908393378670689491460300,234622859526584358937813670010551050447,343615579006593158382684746884321714385,2911754666534079754208972742867,22554980417666104367175560438423764,28559851264043388645261990043361505,131008956414507258402338929150757890669044790276084236843223750901296450404167702894252828671657338955418184335957193226119044216448302031077,2562385145877157041592898863635481218083069212703924188763103343647465213429037257562718006281250039135084011534080385254,2490029344076792296166248723929281521943931053728408749531076584039310504970914395105909808129273466716771121259346201613400621031662,20991059121181783032739767643432295252443763810765014952153303885700047974199554263378380314772041981315644020408926203355396,1113221769330603846348835138920962573216661675761863639413983331703817551968302011948426364141109907104005,43893452080508336954212252918063367,674797538645736481522318669128913963364555235109079196519820831402151841563505695073664201749844819032925377644798216,22717804271320576104158571121615113,3654609367805812279365150908684,27098557114181479363932744042619150,41945280904157293627733153740464400,348932491227475346269392866984326144274,30506011845625926320794541882089747,50420795537760240583933042384109827473622100230594404563624212,27098388731364037204317985048862997,40891873363220765035519320851718422,11196291815866810011968004041531986138970038551,5497680695676295165802477989002853644690849515979918905341989146950604986674919034861149583588461750305498172618258850072,610769278558242982470815523530958331988518053905991574234673348987416314035423816958611351949504220998026312584601881,4912451969686253803995791794458,30506011840789780032247877854732574,568963797081644037650810132078596015384144568938978504113779462953234844704038929468736859176105419546922,212686783750385253642010752775200612653,285803086440666001731105780169392464174,16950243382032016258489582540312572082906767666,36348613611995264138558119378985268,233962301555014424234150003593870057781,16950308711590272831140363584301844052973494583,2308641084819890700932639740295612485345593,27098388731364037204315770187915578,26611719850481367339888204340011324,26611719848063515574542745813033278,25962752060549764190503218990457152,40891804034950016725963358684750145,233962301555048275485426931488470638915,2562386379444304767748220818571783554693565254168996280364983856704881506193600034190950397137620451560385373398532366663,244591987919674398055284643812219461960,9413080557203035862775842532691070098841351878839115118906381793756218910014399942212839051565458273725915465,167496764154242131515875698533239005516,38182514110635355354390344278265819433194055826018940886853365954105514050393470242002289421425690803639616119118,25962742157029449979516414812234063,34400779244806634040559831465861458,1372173377229392814499241789525509704950102,167500901765801272914254818874657382745,25963197756447100751516811624718683,281811183622982011441178835392545431900,29856964820279729837040461594141024,244591987919674398055266631612733235554,289786876145964189709578563828674339171,1231721893113375446644079654904418688006792357621139924441069215736166769590105157990939374444983892049536867457889137878745652889752869688942979,38182532481019269939383645747308951963016518920740946858640896140348389241681667306566295190861949970693195145706,13070103765463135331502226614322835946057890073998031692268,26611719851690145459447255248675309,18172920292967542598274927687899862916376023212032014060544135704169841984637462929479401838189940435824285366703607382846555751125721584,26611551471292030678585439728968177,244591987919674398055284683396248674803,29856964820279139865489271227326964,1372133491951551531705319324166328205877750,11240844267715249124110089431537633361223131642,2582562669392993099515262936617690901575999494193323522465233589217136349838069077692548728680557701802448906677062312447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5944127718101804831563410941109014288280952554618106841091104102552564288157612803203333924931077804998377095532372232373851254299115244540268677585124800290857284088792162205374328585827357628154966489780480770698488973706405213811939978716742125541327309267605113038597479570927600887163649776826730289034849256167496966165323091542055969163510908944485407733081005215535835082376582485148618406845923073482455630016829417637413447405577923552247305972246055543601987096829693894730873571961173185071929375273764697496653028732680288009361258351251428790748534592600402775357702325404243458592927266561117588400205747981196188702773145624269156381802875534324535991430048735722600027073921381423224978435372651359830829098194408640764228421416327467877525772739146128310641091326355654077183682743067433096578326156085767533204738088512279983856163255944799878257859971845786477326018861369997084436584342508853737465137845325270117604832933516066360493944554754845589300591093610751699522924817816139409574254199375819914425553620950822585052557695475187009716532317118258826874945769747990383817808941471091264794553168687082321198867988827013257420800260867918250971326515701098662639478581506502870973595639393203361028114663008524364178133724158123750396872585748854195547491673310348611665094913377215899282707333925945200296898976876290708038281990188101479468557705410215103456900521144600620588198993285282513162465598573230997835596258698201525841803143955754827704483921806758534840385043786204022370957167632995095366118366969365545365337653757656901402106109217732132184516680918437495306717687914060909625295813590825770706225010141308629964527171415313938146539991395757180683018182657763756286507299093943236077528460642603074129269399650464413418500715736378544751335586829360532537502448088632506775852506279472796400097928022303105929978097808745400280443669524755220849582505760411634706714605621913194650070613282460496591436554103405430177049101276001131561287981678332646734899968613045762161447628023534678212453199282588307371698794373983713773584263613122014679197807008762348951129667207990705054978046776062488909301187266500181124610331871252680399776772798340517747174997647052046932448747154230815687007069605230742154803867191920574030123549736743123389853446027143483885896533215866546053823725777541269121818291782219448173984290587698197763876841022919442183674073211914983255200857843483318264761580424559149918397701494542248469894424692812602460870796149769412356757326265521864577029914560049138748451999797656608507404198147936992531115650193597029489385741964943698788583796471233312063580267858596030490113665265763413691121069613883557404498523399766475151690381663045754988366559423590490213025136764311881853425466290117271568415175485575318435295417191490408152963860667178351731190570676926189557941710064720134437262580915671704709961603138435533729975059282956834372365518209420452189662849884053170214263434204463499064301886026731545797008794990040419379768016073763948751095840197026170094127853932329951190257318735490478035092572744046478233352546154982634749258089918552161582424031064373106187092346754731076890536272528798162578415072157960801089130739506352252142006151975985750785743452355613937107873341441522837285803069344663158117313087102996216788295649294041883313249237524187195313636190837810615499304308519663736256565932860983131000868507463052807401097184076649732)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [568964071288992016604299034883215307638295276772095961252463315281257987002903765943951268596243589341839,233962301555033768375591555938642797200,281816538654496022417107622021683225233,29856964820278696837386727805330067,109644320566588113082320070780111422388596600751126774704575220129525337457220084384223100498487091861,1922029796976808777469407530100312333361818,30830530399281401442425111318012571,5578585327524833078577420722447052096085697203793190931523069611068522206306938375473667051748002076441852514235740398236,13384316475413588022744149265150320115795557046919124644542142074394416919849633200745813136450206,282480259840117746647797676485285159583,233962301564917945138836955728106529440,281815158995071367797147947480680506017,7798457531546492863548632660783841195020193105894439998104072338015016845677324819369028854587761473052222117,2373971972710176683570887388938277423293094,5516518345920857878089835913898,3248500954916242623680628400812,233962301555014422905876326294680806063,1520674927042515682409854930635960743669192872205722289,38633489352893529549342421272061348599849955954492823056634943352699211750728428752798496225563605521292182266547,5659424725803304711768525432153102374570773121974188900816233568252830328008298469793431356023548648174224969140502340276,36030112684215628106932715520709502197775652596639927794217745913798651905243886328942792931723261547987910077653259911275189,353595011656118440685056017081438380726,379785911385652039044756419051694080712173899537837672497984500391963603849700575675765132697821991823884869106920402435854312122,2218374059200139477328482383776838734909182521000001716375016565329095467423500082152559999519497543513719150403890055473056889021115,26611551483382321892399853842047679,265859879706664532434231938141869580993,34401432941222511394496344577286851,40242806545342526425341584798556868,233962301535226727746971428355734250183,5568527966194810448762444609647255729147870571225567683369328068519461874269782547263919510767223193314273808621446439626,4660951425692827997183616584337405915418821751280371467032403473702778884245820576547333074448037519904842443,40891873368057206183740785932608204,29856945013238511299404872841339597,625545030881890908347464339766325390909035169271751033118549351697203173532360705482392833601802274537768047532417742,15700944276184561211423935978098666178798723794,233962301564954216012694591572492165844,4660951429520950776456411590869167700388470021444550326354995667103345151657794008817229099003243682483774165,25962752060549764136460023461880534,134472424053346829530912235396271729664673727685338,3169263123504034410500541162203,29856964820279730161299629932978908,38633489352895716800067204283985721102077073575858176226065836565135637521334838705797695601486829034469205320413,2727453738700864805441638006665996436928333061621610152238625345944601417755206374,8238815992433418513743719405319116564704112533710523112383978018990169573993146679681983472688456575169438474,281811183622982011441178769421579330315,4660951425692828078671023516553766805862513874633259759172344694149797082300724118445302978945656167747134220,568963797415404254620109407796525919711035082556575485335390968634016834047668301007445745339573504942861,346278497435313939672508409063586046734,2874765256281948949407918106289586020098831,38182514128555773948878140449269829426853386421227123355573450384224458614215085917439342927424660414179789873936,8238815992433518654454201327289461115601292484860876175658967740257303259741186812531339882121519241795576600,1595389806252153703421801825166832420255186735115379481,23775039039284600272171848396552009988085752604,303958660175725748929280560246533210913833785245446640123822042656299311919509339721823373321281617920211315145354854092163359544,233962301555043439782220548170882261879,104661060008710884351355691594242804386200020078000980205052863,4660951425692828111269567016742461625863509476161072186077044466614345265088256875838121689123193867187889088,8238815992433418513743719830307592179018238282327273313908315827043134486494740792140220806685393930483246023,817167953395217140468063136722080418298262433166369740,3763488853013401896058120709069,7716738483852169672025054631319820729435825110,8238815992433418513743719648182383532856137883627719549203418329317493325356660674782807393663117192494949344,8238815992433418513743719405319116564704112533710523136909895906554173347885497814531401738402832541668189181,370207279380390204532986466533078377471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27454179835370285459018361783721255154517033335615490837280386358153641040090377284671074257870588763261914858095283446444742099688144745792738403497079167407699648662689862175171174113543915522095431372620868618727197707944558997811576509374229664507809587344349576898396947175534759758704033624695430994910209973583154939977758587140083294279592209420755509947129808584919976428056179497449322423689542705210120789545655771509162748232329022487923039004218364481209007258031828579447869291869041737918231121782015221777038992096997354937329733983750084941612693624270759463364979117913364886889880499892593766669567913137938245446353712928210583878445032779677139297848584491685636522627035059607750423939354820549800221375258503089730736705573510988030852735041429973014718923625115935102129177624936038429631302923175811127550411552956916467218709807462773401602708986857155470276271043426504696267527507822538338422545288580033589144909856840189861964652624934360777288989925522874800408629099448154853151467785624769492128671452258390649474795634385831911337865564904322827678533661097342438854188672599667265443355732046354111899370117490152951742990773051233413439430965841261909283597384941836387106883406692266672104581216160328699821618499541526283867304635562520244444881456924611051040576343582663115750651792101738781547202045024894026747743355186862938497852595523240414716636804071732816500786745441091792568145911299541549787965505824277696820400170069245256532041729456493586948676480435980634277866716092288583371592703551720167031169231981019092140041783161395799581433176893523490935603830533396090730135641933073619142574695225305716798306149689767684868967031387439497789368243100554882063403977333981271852821824904421896883922843854368050179015402470114388383986963093388902549622469243859285933208578760513212671878597758088200228948161674520938740295503452555612898744814859668475061085582538847473306777786011973946906340189862223863858788229636928637260200816761961117795322054086904241058291680796149354255131752671945507267471066767484600131092452143062623680455307466091379858478244805106563891961117749161617840851067788541656186713687127304174844345307582574914343301029087948893541737741607588155782544667052031490087322575738842492556407843746849572510940917882668057859493469288521059678755147046869801704149860542772900801440117337779748419804100755210391793698882435370070149316915587976151306198739234162399852041577746448970940812819255892878873062283781000266733058256298365257402590798886842813676550410017339480295604212735404705147174849110242606881612345881352687235191158518538672148012669889650677280350262313942921259289423884625138599777715004499952236747586817859063808288983648643824065940114893224699431055023769460297683563677807201356966414980031712448969848615194383937874422063939163111929991439212428183834021543097934290534971216426449232128156923431740963451557181614572825132222796818575948166067275123867811225059336565427496095967958941204425272066277565379590906971237953371652331556834861)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [13384316475413588022744149265150320114991965425146360235662492360461663593853842204724642030625792,1633827694752635256682635408343544935985661945781340789754667513938917697993730284585614910465,29857420399139886651762124353086466,3307908781126934531351048037379,3307929335227231365467203904516,25962742157029449907472015451137029,1366734840804053956537292051786639048025094,3248500958310695756813893379079,30994037522090575153813840025560072,28559851264039846546127481236923401,28559851264042208053661078337365003,28559851264043388645290591843034124,45191318283739038639238790670099469,2069129481395296976457563914099343244436494,265859798557219077198984157954478449680,233962301555048275485535035486210892818,41216391921714895419078755432703040,265862475864986437616253342092771206230,281816538773349146078086672142931600478,281816538674301853677060103835632280674,37159741609703309695206128017843424,38633489352895717267326606024563137245891589291427850115819802755156101282533247913987670591744936760763903747376,46359081902571649497250833530457605365778387689482302386118420452252809472845473478370044641489699305788855319387526044067121,5457512812984403189092615918036407940953362587301961424866140635980289395963639769833458889396585991179795061540611695924,30506011840787271275027462660728117,117296702589551040561182522198832823260885560141123,26287161677905389708484789324064068,10293940815258415375016303779397635746593255294197587413588089391651077231370876712229944526988719671153861961,898206274348655243784196664315031840521354450120502216582679610644466835451306487331730829937318465971532,45615424231674233048614062922359731892256967297629704381331366615915763861373757819868548671299114806269930539513971029943629,1595471651815824086181754016966977393485680878293198161,4660951429520617016257843797716237814067585369477787404101163329056855373016095721254496980516358389135156563,497001435551116190677891877327661894438981738191619880398002169176,114009616956768081940358183704952290823501397632442,43893620448823244052956347889722845,2582562669242246015755757526340679927179301690699387932440907372495900920067635381051685087341943914267311657300441277918,2562385144524194609876345680361151995325047327874783775145355513156331291515272588775129731176657027255686858413296428511,315254232085235109345185253062777685488963245358963127714441331201641012534671513763196334986592235417700171807565280,2582562669242246015755757593106571585266635119895614410242156691858419406590512065209093199600511990853440287145891833313,312791456391266514116735370125077839768268909249477629471402310587523606050713403350603042427890131405113616758842850,2582562669543299824812788263218919418986829688021853919456958584213041619575680992373489336627236207422010527555564709347,38483182627592176433738433217057613677659430744455212741542381641098183302931819103227427868163165344471374210532,315254232085235109345185224542781622138108503296023079606414496316021304732675919049388378260609929854636296474043877,312791155337426099838421083187858778894180968771535267436547325986483996559780070382816679509964557904975066141140454,315254232121984841896092317285973718896295220493091106302285648667061563044009990284884374284130440882555752108107239,315254232085235109345185240840561827504282428378493846848446165998385094511893926842137120416042189960102991110448616,2582562669242649678239881768888582349258103541201631337389624916594846210008348828385009291364798183071804904861855753705,2562387610757402067555719516641380756101113097699122028791742066951486655482170364460840742173139190028618834602811827690,38182514079275646952932261131330395109780445017239656338986657643117061469040395721662732344142112716789184046571,38483182627592176433738430730319999997955192883998422473003646208734408658114595998343847914289252847363064702444,35038548908552418394140950752470323973657016749129351257214585684486687349706855021010941742330358495649067455303305513772525,315254232085284384550766817493768762647364846039427965260351222813590584109037325430670598397904488011773947517445614,312791456391266514116735370125077839783093916168494242554567568652522023920944041227785527885102599151030232865154543,38182550829014212899740331122835005976125968334107050054610915859969786716409493979694356659892946534875097310704,38483182632078227770519081699887181219019250034471857631137461377945709211586358798946296426577182674706147419633,38182550829012025649015548110910633473898850712741696885180022647533360945803084026695157283969723021698074256882,38182514079275646952903741632650989067707078266040029643560847089697985484513778714209102392800387424359888823795,38182514079275646952924112987060806748143047033688619718813041974546946441715574999630599992117014816488473863668,315254232085284384550766817494763712721484379283411952979436149993068868107574854911159690735582111721645099957986805,719027515827586094464628760806857853677786863379175200397062584141467211083568599643712534719245842490878,2177945402286038221594547377742601469306367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2997048836279933991200944025204597043146872847725431257600244489698167661189664948841231760285759663137576580614039506292920648712373015946215678929960671144512376754251424544342486892696796460012676608198729387689731969437511738555558352611663238834731514211123686193622242281613639246804522092800834785594201340603349444487611165473253551463370339228594605559939178289445390993345538582297583654654273273767973458881577454946747950711655815605348175423924158811043607471929040092017286701210755265324958250352369866236323534000177910699124723907363230429169932053600712424804926555588944904917269545827323331750004802934850391074895727295407490632910628068966449251830438957388946232403036009822622799667230217081615215160660377999047233773122644834666837690113075190497513478414019361035630399428824302574339064678417824511764803131493783994288184218675681480767983399098454310225101648891881823371189164678513127944061607257495819186756459245504459395290070822379422438926152920312913890078345965621534942069115097296082391709345313656393173133996669103540931639187986232639867685600605105019528564713875493385800080299563343288064726162021940402134951532612379115116904169906946649060930524916785924178680374319267979827576537579767785925077822793011921223014415150029343893491057747305043783955014168975679811651059391066408041457317604022131324480414681739938496919929704575396615210781328024214184697030203683971354190360427198435691522146182061454942412151755671959022381620942637128891274970904853180075712383273228548372302132071065629239799344078654915897837639756165682994695230035955051693396369915222609904955317380086268879887124563552102294640208696731787838924156957015823326241737458480847646863619343728833078159216755718735929857018787227314102167157738404518588238083433017803744115165311267928217273180951019291195616521187429897706789129544542156821801451306333721595681703308113573188188089183558442632301149230908990215600598649614652024240560318434442899971008233423012948407234506752490969945515323561850197068617328500789745089056789488307272782348106791937508953480977946516209620145772223825321712134339254105000995168176537755370936923776173884045804526281905694249675347732882448433746576369621455712882500032076056805600500418165070744747577467197910075718784784640615518117848319961303353410156607230686764742707036277565498787566661554612487475846276213769831119303790657147773743695830143858809196687995576338751342604429288868521407515213577551354096460410867258198755775468085003635525442045634767010122759603828377843811594241451318179187826150438597917243160840155044623005192165938966859633338745090887090416426456097430310937481137036140530281749284423741813749915159352003703985910464728253601393302813326070536139347190749794493666873037990101650980097883858845627602529603250619701830929430518021619548406100750470697315067459147014554088676858237568742838573159075530375042182633186288252923066984824868224338634262183457680141137797924215539811822624218707132592816835923746725337206557349151452579033781538259647587758069080545872986933846)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [87771913553172130671951753028180890341526716721090722704095121961648552366756953353992144181654562464,180782877794034987967816578432097330850,281815159004974888111431009471082800816,186104252313359596696378314380592457549,6037057321082949862602305185306895229099798214639984398697144659414231205298241045609719738758413302045452199,373681555326057764698109640489188057529134490385132400983206779695924670867488933150053344586588462312388573966226921031934781357,5003421929948979708330427592696055862475095681607801028117996100805050119536791750648277049589515008017026107418846799790,13364630300459275581077350427249839229243026060363548600240,41649088418933492823397158350245163661344279884393855458363823525312614546979570271423208848530399042126919490442852992919473,43567457716127400073773138435024818,49455573574317540314181930873990986124224218761227714190285030364781573952713794907071749893126440658636699183063,6037057321082949862602305185306895228437190113906745408226124562116996859686348640421481624114996104589846516,218668310008786071160676350253593307133,30411893471712777071640436028472061933621175263588367912566770566390722767084159863937777511078034816781382166803987040413695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 867964909655682516643147251195157409071189949699718777529640825389285328027016312179214266417202154848777750216786968457958067705770350773527861796898715600934448010766687902626857532528533346883521656422453631341918758089039131675035146797008916251208905899746503371774838570071305012749684570674984591439454192833707993316847856053526066160919677934030820640011095312900859645603999524703752274422528551483764692133119508678027811714325756657090688912085317340572824582081620435514480381856873731566384624513251911550327285157017941686488479250031773399721706583495712203105156387912084146982793969737125110324006284599079487348801810917277834058384334913131781695832145164143616404136805190904017766815230559425730916533576696368751147108891343317299845004208651882798235227490601489076157212068632623754124624006362936246407146271318616697438062272510894633895498595607294578185080568359161780369194737142356846891864975036070181561721475656518157835619018226386674627094001562692230669699717399288500191061337463883087760098461371341266737338463068757142303391699034742646980598511841519596592538101264310061510117811102102127969194166579496687634776112706034549743196183434993148502848720425350544185952517022430555295948940010790735737128758534722995456708430480695429743438133953686309533293830612457905732976286994718414803620028342565383624609208294399855718759224276989132379047213521455379771002793857490900247979597046548008186348576007808769718374686418576964347571530633606563408450293788345059432780862838464554019155659356659777080240335790471008558268555351778137982985849074957927920105027658153214943229457721205711547655759316510356211590375676782329860191826459992765076885128007005076371392246656901307903482750738758797187267766239142805898918994208374166951993205181713557980750033990142760609126195292439894991694041810547785209543424035683905559269711224982976668706120242822117380501892634313002114353476402944721764569174141654714997072425056998840198343978941853760433891241870692337095150783183524047296296116200386894112054203423094539998873282579676264259013907862946855313504927365746815466499920852930658326534161245569467770643991426061391807107992762551249995086661460417486707058188663314543821578455635633158792398113599567589668687064523050431098008098658425043224173751330377761929461994191222955997993467348589792570866677204093783758465769207422366405777510895248146551378546470371808479829854556578522579306817965540902736463616614738837709758524068607313895537600387087122033119838061096117736668714288245092048579043503225381196955291803242381705563447854017711515184922941003495355443590755183197798763760887715422784086521693230607394490716452595620492735604274050001047129309572388286807832993403932844633094545327683033284485962857589432279709795180338747036719612607736569557825711268889032162994568789195096060613876)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38182514128550852534496690132628896173254177368601253004769098296178733323731492367564423682443961378802887665676,40972765237349426949959746323753003,233962301564951795799764034488533231660,671103600546422749731747801391949907799175966306142444498950991951965543700348179647159558009321542852673985697097773,233962301564951795799655928293380368434,367550364733101961323340660517142538292,281811183622982011441178789212788631606,4660951425692827980884344712826252741310257018050096077110121922320077352093334119612648110677750844858935351,523368022091830167774020696194158103686244464102321718825042322861197268019389462602405092193069711943492238685251642,895967350459632627099759526334199084954453379606873004544662923839739725957535609535013606183943394633883,32534797560062344927824392198826141,171958756209760191904382753602880974102917021490860046412017713848584933475271358953959469363090585988560913454970472769127557278,7798464258163324783526378158208635011959127377062241768365227556590785902995539032730757661050885233879558306,2562385144524194587474523256450457316140715696816228526732874926334163897422719994934208990160314773055241318624691071144,27098388731364037204315770993223849,2562385144524194587474249716553631194861151571973327281932459944117205381844787162569626554276462550720981147177529223338,312791155337426097103790248602738182966449166500650302970270989272119797588474995430538068218560815605377259584727211,5070913132336810586925625682092,38633489352894623174704826703074154324989495115878447752333912771689646961767722062289448921991133628815208720557,4952060006904763897976054524078,38182514128555774482887142035729466549142860075350248664046803834116979837176478494791691555531436971851134380207,38182514119592420478717357583191315300125374066009835027773065819751650669147098526720300394054703414739315304624,38182514119596248167485727854058967179022829903399203074277128941515395767708315944468899301920344562799105648817,312791155337426097103790248602738182966449166390168410263701078317599428766043453222397332847306577252676131367266482,312791155337426097103790248602738182966449166390168410263701078317599428766043453222235073570477363889284553356978355,4660951425692828111272550956160920345716441769649953111117647203519129351392899659699480646105269067441088692,4660951425692827980886334127188697651986945479509052536940455412073694183721816053758496357347318803686598837,312791155594304672539232312902448808085346990827738538266271399491452900867315398074353058846919543715732875202635958,568963797081644055554993018456852956671000867646832394404521223725549178780430458100624594315581700810935,38182514128555774015639977928030386025231861850760723594705189568599186411261126783681126541016316654328177862840,4660951430067429697453099455572953584204835328567932940987367906464879335605015020774166258658097984935405753,4660951427880178972670087531200451357087213963214763510094155470039108729195062021574790335434584807912351930,4660951428427258664470033100242841742401341540264384276392065803491399003402573064851110492374298876407031995,312791155337426097103790248602738182966449166390168402035776336497200977399056793434208687568378922836950746868590780,341189497622158576710943570598282265288986379756098877709292853107152970375540923944185898330867099612487921834404714971098359997,2582562669242246015755757492965882490915081653276621593382470991858773696165887427349491162199604872700385090798142728382,5124464892984358612595035245249102462234796081919691197458307847866943734498860846484962010565868808933076232014412228799,38182514079275646619115020581388938350396626756612358183261542083882114923331321104174195253574750249935842683073,20991059103942202060589053678007346748302553670192994131048587150078368121297994939209801447757499196199723190239091348318403,5255594769605647485514033042645357373049281754103989583210991733929631341538464570426885074330193056895018394899416459461,5366550819054694338975810819567361789524386299889620281027934128155987294047000715508627648103948979339529859320120453318,5295942423950755432227406779707904433585683407116946200598970786375578960632477714092973282975195210511204381961490639047,651402597448225510124606996676080504653574836441638527583284358165573546565051393357130061628429858204798207299528904,656327848222774820026141876688598456379209803850446708416777894841104261786488544683556844910290472659899035798317257,636626845124577580420002356638526649476669934215213985082803748138981400900739939377849711782848014839495721803163850,46276480200464180960730147523537259374527575773205886628800059137117086548541184460538764986721240596462655599239238032402635,2562385144524194587474249716553631194861151571068259589921938472939643360207211293429946138172856781095741767534969465036,315254232085235109345185228617848039125040685926917218213895833528091899813120625829466380163659025067684326507915469,2562385144524194587474249716553631194861151571068259589921938472939643360207211293429946138172856781095741767534969465038,2562385144524194587474249716553631194861151571973327281932459944117205381844787146233415054017031981732503067315994208463,4660951425692827956434939035814079388476150727125531587953881596246449767106169580873320744491720273727432912,2562385147830997679821593719976276193603912648532186728698757267306299863752351378025154345308588594375779156129732470993,312791155337426097103790248602738182966449166500650302970270989272119797588474994100579905687913482566308098258086098,38182514079275646619115020581388938350396626756612354768518198036816291901466468802096381600911266469571876464852,80118145535006691897722397056713678757227759259087732961032457866345735081358464927191997669713192463367386802389,312791155594304672539232312902448929531803671411832915556065467958492093796700887953273924331455318264652018107918550,3712296990905268523727487600002932307531918526358398968119147071506733867666670693629927592172523291400278542861474048215,655096535529137492550758156685468968447801061998244666504234562109918574512165209375663626986844199137221185204496601,5366550819054694338975810819567361789524386299889620281027935534398421507551177874239946275955135620727696711648110815451,38182514079275646619115020581388938350396626756612356576323497824891839381369228763090820893886020804736551332060,38182514079275646619115020581388938350396626756615649594110695560713993747186958565956257697430039072204728150237,312791155337426097103790248602738182966449166390168438237278552751162285451930179826857886309038739463971656198891742,4660951425692827956434939035814079388476150727125532004792668711411390981851967759661910881967808647807477983,55317535860915013011209481954618279748140551542615875126706750201007164576611241608761274231922671425667786189024,79516918633816590591382690023935608478219584526567203074131391377633489570929125165665290726126691675391211448546,38182514110632894597074256448169357928706623143628089026891902016978820516021157398123136119396941432630030739683,35121160727126481013963972162261708505595304631898369990737165722574278596053015780271466512727913594813685636899203482495204,38182514079275646619115020581388938350396626756612358183261542083882114923331320536237009743837533751813110606053,568963797081644037650749394020273362851092618057315852703643242067970783964257906454742972322808948959462,38182514079275646619115020581388938350396626756612353764132826636458530097029435720638731931154541180580482099431,38182514079275646619115020581388938350396626756615649594110695560713993747186957835759795359217364989642818037992,312791155337426097103790248602738182966449166390195401479373946748816460361781864462881619465714196119497111526025449,1419778842146036702626886012984261816103523656264027035166859348331010006872819421175633293205559712163802511807189568538856149592298,674797538627381771446026785889480236279332847154963288768784147788822865157622962514771567394798999242481694480607468,38182514079275646619115020581388938350396626756612353764132826636458530097031429968300414464435561148377599158509,5295942423950755432227406779707904433585683407116946227573728601651799355556849125232200281653696212506020157012333144302,312791155337426097103790248602738182966449166390168438238082070867030269473909695549556927793198539431665980405819631,312791155337426097103790248602738182966449166390168438238082070867029904098500362823827376871990360360911066422683888,467937006096263716292432716209786802873672300463533794831480634315401932688476160516267110269907925833389659899668721,44045416305794837099758831647399924159762323154066304494456606224390863615639694843572012408741061063808288019719346435762418,38182514079275646619115020581388938350396626756612353764132826636458530097034087937494340722103022809502458161395,312791155337426097103790248602738182966449166390168438238282938122562277882943108085370022197305635735133915527096564,38182514079275646619115020581388938350396626756612354768518198036450961109959687993638659157253486357641225677045,2562385144524194587474249716553631194861151571068259846043077315428069555445958287576855651471916963292940551758228334838,2817314029648910429025879539433201960141014409413763566607405563429775731139485857603138556602456753209745918756273654130869746641143,655096535529137492550758156685468968447801061998244666504234562109918574512165209375663626986844199137221185204496632,30411136949495959746375578419224021463301476567928004346832052809783163846919617935546093486760037052378827074439327009319161,4660951425692827956434939035814079388476150727125531587953881596246449767106169580873320744491720272922126586,38182514079275646619115020581388938350396626770098913936800657870131811229061888360395880136611547385116215060731,4660951425692827956434939035814079388476150727125531808633239480577617111983548363656543850297185054811597052,312791155337426097103790248602738182966449166500650302970270989272119797588474991442205043756495900718531997673302269,41979636580850028591405075826180380645699351648771118627486605899982366739562846547190217308431950516226250935169728955656446,373681555305881471593365322530388337285311344469631579382783830229654814366722315369873259114044218884911041969376613004782708991,44045416305794837099758831647399924159762323154066304494685773998986385850347207503538701467804361148422436412426636859910400,33137992820755735217052229064859202002593645922212751876957658494412641014488892289799458216654560927337679316720170202933507,36030112684216379640559203147342426831566625184488688012633396576157278238354776635830829606425169931667393203638230130469127,2308641085631177171886985717294269946145032,45615424231672880031207812493475738643119119629151290842153509904433603367975667280682679531954749806431985408768891328506211,7358112523893698312691878598417041120851727117341565089468167678520004293426395821322488254156999211102611923,7358112523893397939514952220436704320924297024075449084144711274224230490700295821673550351579652232059136479,493794572662647593276091664117761476960352661581643320296443707554375928345211571034599612945935783674004383134231039]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 886661554771983721041327382579899633211983692035501897006907522436960032598878984355139744088141581809414418537331773970904618128478047471783052591355762817074002396270889582010149243649178395399304538782174723138407040522358492806457167196161106912116864670875195304465755152354030829809321840009257811810667612342942969659132637366749030483711094420194316107577539694709940888073274984002223148844127988808746753114521909104024761386746788544844215245475222755491755270234373066910249043001419628716860746314360867432941463432351717775743924346314156825452975141291115720777093881639426445652098374814231927182755633819782312274177473060086637389001509467949575013354050883069175427323408417823748215500342422066884128642352687160244018270751965361809877687854031818350266460188805491976422051871583817737650006150739499970412223108583457142338319165346498660311299810843730585523541354968896605226509764670489036284683369182982882231296800247292445634120683431282370259985857748468099996713032101667424745057975967974306446521705292477390845873242227446319026694316872999246853301419757030807335161520659675925506788785518332773594648131399946575446040112525497135016066401122431989562599421530766616667483033417956993501700130473475756007774279475953916237253842979643750369011548902787455931792639949255543224514535591095375383963675677700510750664243172916361723395172593080419924118283260127531213587134645477280560368916508327430910681359768530350002686527642007704295750227220619891336326287801044429122782821515234275555786483093736919540296014290796965008412219573100724791994127995369839586794478302502627446446857648947973775603062216005535431931862211340783940724546472444752297873510509116490099287658738261613156843141431885777921222201662247709476223602981987416070069165479076757342647670980985453300186009423948500754718948505622568152467194095607071471013733019221761131739636239997888206059062632132247541189255527409719768665813904214926453302465979378190568124355857638557747206605738044464704801594077737065461215085025320855006016266839866133940552908468624954145294002320267300988683354115075237645333625242936042917806675190684080610277562059798334202308118145897314299973830592601188016746570714241262032143450184336842786216306437145847389490162052272125816816795108586607979627484748599010136027379784190060237397043071370693532240344239573811216117104963864245786494454359930159742681153174159020332356696379547748763821840160111534253666066647351042014200651622728712561521235429636931636098059955679687488468707132568376010911494592773365555488098229568422412325919381188324575539526450488674436082958966247377529796498502133362628947612439085305173621140579166818178476562689755238449508854901300303273987042508232515896828968153905515227155754234393901787744789234534285499732192187297833907838401918223191279416327658483633729173797220779104797617445367361562104657596839497030256898325825835298856548735637540454520643983759733313427399917680009526370674669676431854499888846273689739837062630282822315624946488710462761657012765858703211223201581900246336189983810790965944430158669195296718045754565290949073306861476440376592149918387056830636160282154515704776365497762647467957125821299620832219250986344141657002833191032497312476737566314499103884423016374897213)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [315254232085235109345185228617848039125036162467053178052862666168538410677234920292072712247813091296208754751679163,315254232085284384550766817493271439418365753108460819519312945014046154060849256731831130519536613891267854438869692,38182514079275646619115020581388938350396626756612354768518198036816336519292413723189580365432557112554940377792,671103600546422749731747801395928736561127398178072793286678709726753692508620432021925714598827123228481031191997121,109644420801002249915676775299357103995058411030022847068352828025748082358750712586227275951885101762,83124224954434443346064735888340869204325787218103437180844128364898489702386019790695840789638763640089815362348,11107110614472424760895862923637429401348746227,197996321197241664659734027141842158358034382894108900109257191559377883517005641183890560804328716175594025553756777795712787848615203810293,8018633400869324356501608889394446642624209225657672061677485848486681363931467694149829218892950736378342393,74648409204474059125716739665475162149407700135731448085540498323188834371560697814651065119516240891,3307908780684068545184770796540,4660951425692827956434939035814079388476150727125531465348245439020816662235038510400425215905059335538060286,18172642971844177415402799839767918682063448335640068384234188980604992612481687582746292552020089064135192996756077392263455326341770239]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 776832344170743090467758542649461771157440653995583977134950772441158242488164084769520137242526806500089223940340514350881887776359707440948142807258309602083035477508542675582213538465562055564741772903093123781264209890503150660533058464253862068383221078975885225740255101453166260803102318098485723216897891670786468204954265507144463741090764773753178661213660712858665184808542297948343631000811286169712746441650900108225151197049133566493723783472189509591334238586569215537277967956512708750555446437150825477883523043492568559966106620193050074660573856067502943792464417499360896346598327753495195790105568983262994204619269156904640491193007267303414000152562604133881636540409988384995333572248881909275590851844446297361133460841842926567081649285675034547420354918887759005461497421230486280590838926587169407251237537047103518505430793024279313175184300457164131487255063937702381471190329686307532821102358386443363950285771682151745557071100333729750469589759846423993770627036346458637768548052047285364674872093186060845796030819128672771175295623653856568111723643033168123301068263085231326508513147091288462593046981281796481368682320118428373790269590197624702199442755489993486200439769559253071677221903853343710726481478489579885655215640583111237660334357258169669357712846468500204145190942445718814962068342455471484651209032414742084992982258933715281638314495624630571284003609595721619750344587357438339631618620813490423573749839861403723970414341842424194499110661884617561208173411488003224803465454703769629287825919972635137438257931684655734981478035824646803269651034301213499032418929284236934345339030868956871293942431687686919997328757821826782042025980902971321915267680592054127018865990371020750414520213199727998904258351061580921159708411254481630123686445768449535177644650095233126656755329249886068712344670087929193238449649839012474593684463689376199058969709410006283283189855573155615944512723475892348613198714418753512879168537813162254573226242654372301400744589457863662900381412882906226881025191780682935471516807031048411473056346227145878576934440099913019231026968000308753595450320019592639969293854137503218019071100326678268068090165763922780642994773992757239806400869723131203210475037983451816433345925528152724339502042793560356370986654482267403827854638597543253493521760104601657778350055271524347761220564875433917087970726603725985477443620681127230646296672211681625849445803844907113782993385650298487516688751894481441134189498089110464824847784667581086650592663258949723083425944096713612508020488627502708001038339877518566170091507657757761077567984553091142711414357678802040314117048956937360618404803909512539235702060964322534836671843847604733422277461144989973921273429447127007422754876762003315223307372377521570931163714752084975434461324468251048320959040804345276129265883659272534)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2562385144524194643470602568101639028106078862995294771057304034786873564469351873166528977178307073169988667847856991239,2562385144524194587475070069131655555920167967474775535678627543752300267344140424252769415888958094570700632214888098824,38182514110632894597033510755167403796819755984011990573383995169157108875528071522116430217445066012836724059145,38182514079275647453525699197664051581770940439903981009214222518603944403749507586149597563384534044262273231882,238303903487589665751036462371772160032860699348456238632900837398421178999583720580474636185881035806181634767198009877562764300,312791155337426097103857014500861533133498706627949818080659924963606140887829024214631602100864870090103717628062733,2562385144524194643470602568101639028106078862995294744089129844849627739591561940234111551016248971301248287427503696910,568963797081644046603174763080693397874120401004057269594386056994631560980327486772091906462091780926479,35121160727126481013963974349512441438741095124884477072124386664213974764280970551952627488238708801572024819068053103946768,6344158338535779336490797638246907630142082109616507087268436441835911692057056148756423693653945672938803768334919162653465895717678580163592432658,2384782972571265364312351946407762734348185851250556092592935190869720725211855845553971581361006392777839447158700502353596865686553,20991059103942202519311176237888626921726260700525961038679313982191268101839341183807800256962446803275428073989256853433370,312791155594304672538898532330537069231729043686703970393007037908734498090571596053011385683326359101137063373810716,135891329263984256174790097505522878772834633921845323941684467406444773447612595462905258622763740189,5013505147342409753735585164038512383750710931479986657502964111764915402523638102565765803403453388966239249171720252460,312791155337426097103790248602738182966460022340300126009539010848832643469133449909517486017697832207698674072005680,362233777308136082735086428895001849296,9119519460973605974202275114811996446338152704401077853661509660046998945920019245938065041186206284597276113,74707103424299607929724838264906087558213542125754818498548825351529767422053188845112866876963412793770452823544,74707103424299607929724841746775856110980513439577871830236412374065489984445662123008982161275161762262576901630,612000591251831030912428121710955353106082700308059486727082903938482245241472691715067064307604004376444994756652543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29582318717038792682059629606916859353759252319817781323870354576087971979598537240826728813529864761638937885259463482554758694840009602637307596365329175162275940318800166784154720419385985089887183239628273589233550744731134725690769644936803537780348898385580414882006071933882261128525963433655106970447068959056310260143795563974140485569011547022024401209693448483032093369614574915106425838822580950723419854023255860255129437275123372619818443091393836016543669037618794456822849275058144106627991571892596527404553185770480502327402718775613751549666665738104960289669766212830275285211791221858841717338998967889614812757026612857752351064786728260474263266466848068978725822934894270430832602899251979643922696318064248305001583287529585796748975572674167327631567874021363460123824839123808010991435129018264650358692831774671110341773733097250309661942018596724706135010182904907814834066041001307544772048968919000187125944463410931440133794540067892647783078895625206002323998676072862991658325503101033274546469718946713901641610048642414976497214635427425739170313112443512819156031368996161896640452129505537110837236216459942391775041766790105586897198377631158313748037548214311432847493026303982539559450491350487237812869660136146452347785034064817136670458541365722199521680212779881856443359324631703762799074517296164280561602615179613660476019616401341667889472079343427387848331524682475554246060547342443275707610779651723459730070048206723567188721522702654645875274755561224730585516352948099962148006675031271330787751786174003719060208626205081374562661683708728843390221952524503686484171916599359549586899872914150964799145108796719122326137408942509321520109033418959823480396770630529812994181379222073548683754576999138550253084150159496824276868952968785463552128740473437323594892007064198998745514117244665561890397468822928293703897111565404441297255422971374059245295254372386536299725291998659162841384325290023263188568713998615578351512061112386621269633091098956240493254237489957210174409435822943955441949913363453646492393968330554540770147434166383459201729722269184015673931009066889180636387954671368882993991000888047847213628753199482957715507682441058498654191676316875859309529897657974940291046429640481700974231947672870686358133655888510244838359644224422768360021715224830061961148862962917667887807154783974955053156133473561830066249405855017740663365723783669367823991336831441389218344463559370368918404690099833435652941129842434504038081821232609414483944511537920816353245687471652500195066721598715926177724464452082650138645009121756012095106777083920709945169240521346885941909311013736273965736857250688287029121145096881176360723467868898537921999305495695901309269926562018720111545763820867076295663462467037841459522160090236046726849569254325252055611134324700523744310301055561)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2562385146628543877438656776859909805194547788135722526975887870425124089174805812144063995608800573388278845671288712716,1113222590450879635522738602186904046627196470892473521536269773258111014187932675515485305339538374241898,1125549915421391226243359989013893581877962308711460601,433460250674449904229666527580243779220717832749073631731894859113295126513874085279526303726422240257741900256227101,80122604103041972675740164392306979795789253101850158773596350061224591818084212967939297453673505035500394753992,74707103424297147272659457376491168493208034801718796383879885805874135538067439847818465491367463535769903280115,43965235583615666814409350351947627874618729360694586365650632692076217957032586239145033205245854521283763173529616358944767]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 435403591321823317133558367497534719321238322450908115483516304860664763395015672662004782987776961813383449133803727020834946057535036069753998463392270499046281918040729058457946465128576423125148509746248695869023669265111754207085850859600253730058030016828378373046881252954763084583094869852563302774519322094870338224549645902142163242663905680865954930557706523145290623532321051811766648157525727761700235669898347463847513281588270371579892139883655697358900776808675671980974156731553020656705038315130438983601386369148101328338516430737415074054468599661652988761627883374011044254535346738231217530367829207478800657747556726091729353251376117912465865700871368340799386045584155256774847106577013543043602403833334104882808601165673268407834056717798097968537004658059311073829912766446711263964317102721278658848899965596003364137487541526458195848398148080549091971633644740452052110764274248109583914826514165765033590050979457960920228864478631572459437393365051423650392126315992661277771465414435762980433866743874436425263779514232753985957315999214283790834680255339696812103890035475789934075653419019798296259580644427914237280838508599555995894981498882160792852263883152979890147237124861294371599236809686668493684345799663096631133250764048701959899329395449010108338045163100490884911399646909578355865655531618842107659695334503466505065320881392405027288435513901163790014441819458690182638305696986159087305082499509986497647808167536263931177811931826590579628219221050776926892798855455821910866489328752469069089508378919198904637681086529527200001546098180431405708331367163804809868277161809498760806929836589039576581031563840708756705555161638003535304102191592040848225071166322086734551328843262388388462590191336135247153881850642090259201421691461753932597622311440879655450023627279446783761763083218780858236342465417006450726609141425407843432642775874774334018780168085166719260004151532340756264296282078478981556163860900557797459086305723047606016054397094953947891072384024396759311572755933546047995792476645064256007569273166548707660460501275794323866188746693023864942685963994098797377055190143929485922536070585470756505589388581123134886266061313111874002371194804661079037109993554616674671696206999827412036152744534533900301842754857577363882530363136369125242914236965655656716777691387866913883638291737061746370706564017769091835661019620377129742121406481272659873886459489807270902356553222686690340157499079467186388330813751605994154329382822564220857397811743519181055185734892690340457079839674704670624543170202828114694561764657400346178119641959112037246914192411073526724823666859510902368145353919385358080277683335852020086417753451485269663238580706216036159256717532253820578226693583320256196)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [312791155337426097103790248602738182966449166390195401479373946748816460361781864462800489827299589437801322520883468,20991059103942202060589053678007346748302553677605497314770153815639231146519545166373409550936495995424651223553848243237168,135891429498398393008146802024768560379296444200741396305462075302667518349143223664909434076161749339,20991059107636742175827972851914181409047487974958501759279506085032340512117719363953502283250331327779987903777964495581532,29857420399141067405472844320518494,94535326041814376957577430540094462992977566190534079634131201068706533312371791711111579267710497726464309341423536429749066058128676729185,568963797815958862357076241714089308638028196265244436801495784896833348323286638838160859990203329262004,523346077309974809932678157072893433063865047984756307659580588480659708322353446420195957159067677929888462124724694,5312051275041930294795177423915219696130689236883008628357001060418409119763355121930192659369771438795533113305395292490832191117037189269792375166557404000255597340366102443348564960551073159473431867610477055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10163677621341392511775406372943095583760997285304761245671072220486295147632277553973895500716111190802796237549900078842933490809261696379132768769820188848917125121461183684960757313847280643191398003936711942090425492982012830315282275942896453320888485507692725414680391889101387675381439843529021833124516371938815244180856852848906566614834288805777160588083359838703151578295242494223892240549886506036963272229722149193222315341989844132039482067383537932420757399815294597300073283289870310569946444234552903014032333150175908983548944484799945639734851433958414924593843553501347662101109114805473358345748864136937734200409478211261290505430238572940609040015197639641025358633805471354314407330708124353233571164402945895677732432444154940092461867098533438304683108919639938767864984584348232297941415704538572729676245542967937914542364361192287287952326671778634841021221790267175794304205673588002842629583816821733764489744337387221632425798974015221609957408948608971292944099775350889552681667413657480787636027442098779746887011586551764713593109895112507562600166951259100057760377054787194300424339699634057566653353307704704447655076971109824657181097602997316781093060805586056035758087438092068862076288360584390720318590212072292882748890131350211271730838312326128269171780690386758122544030564648900739566477477032119806276355190378899063462893081198333069428155658528613424669498164202011296646537011076198223955651735326660156730489216405443405386192022702756876254544578812845482809913296304489670757421377253937373657634227784702826511985018762118790095354603535426024845312694349828918059503114874558420006802752513208516358417693538554534749965443403053560537079969239303236232869881998020252761448206852339048033500080350434130394399656251782493241506886262027248924280027521615042471953197484773563482053198440905919971986199708580308792807858906815897173960169905056903051262326742269670272502227276679713712423041137937375036088926154119304515855207839542427681542608219732537287633178292241547257454438307337239712625739712974772799189335345111639785861715166734458392233739255463032014812466831386058571860565822411558481639426230298468487905730069327733209785434116033753194167495498242440200568934781653598148363592617355267714568911853756851975856638291675992765645124122352813651365394909075252192220920838619318351415745049814237111025002333416722881679698357205398100269183900513585708669111505236965854765511927922882044095530435343695494238723602156290207420080513077787839721165681335486032158033933143153139664254683183985546024669447172355867230836066330327333146918832716167865497571445793293397668743971058076969804456381261672469030724211098175337970199076802264642860293552611636900134718285394392388705248176144500770150070697)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1731605421616690588823520801387195087716132428677305729785202255507928000382370446482417988222,2582562669242502918968932579265023301934501298774624432074500792304842644717608503098205009501705570194706436022958404350,312791155594315872084196940220355961290708001180472008593597507545351879161936053339177609247959609963711721648534275,244591987909753950417911339429269975813,5255594769605647485514033042645357373049281754103989583219219256716237371749239416339671826855106736223186294216159507206,312791155594304672538898532330537069231729043686623082324679232209639715684056340010022700447410656412059031188910855,38182514128550852534496690132750342629934761462978542798837565335371662709221371288429908218218510297945792951055,238297292897622551462995815784267705608569593784212766144840726837418698340104993850720181583580524733979087743448898853675316020,29089831968699910461759671323652198007456655181793152125214732173876827012794187923479765377687396678759436477123338331861818,568963797081644037651174382495887676976841234807517442888677617001211508971927875969670034996420992414536,291120323348465313965660352435650769741,3496051482825508956677266289632,568963797548903444365166287946214776346632089719244514980757314377048230664874977304936135124787434468321,4398207114772507316178437065208952950205378088794876851995836795250683696147563692323183491250798824789914100520137634787,4398207114772507280341699602914479022619816670946050840685139335905842994696205764423284095317286722122219960576403157988,5318293178238208016818009977829,3307929332865723851657823106022,10293784025743223323238376706710297366255921861360185041690663063070610245683982212597994559869156539622831079,38182514079275646619115020581388938350396626770098913936800657870131811229061888603755078773531479699432690267115,36672854840491326939714692990677996,173312846941654870926078480140176023510555579234936038956437855605801413184717420225001688981235628562467042897082313529555530733,171958756330810543266843704769673830769443965790243377941713367506627587071401193199783780763597242924403005348225011274649547758,1257883702847659410451693941745,164842445774226607826676279834498315250,164838389302217861320917777470398575604,186774707714589700163264050118312080374,978837085067056195862012803881158037429713040241415043596872938311445418952705774946532493781357776417785,3268310416200407090720854356986,127619924280691027370098519374015411195,951960969014077732362602757985976058602437995091578752026296075232368839956754416755144723264578999399420,312791155337426099838187422935178344349663125829940487771007145873357093526849256481197471343734231917868535735497726,291111202706453291542035149707978849407737530670233898020383786233237471620872071205445650171049244557925525686509819122744931327]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3597978112274596445670854687801268838730707094315913923898032950767169658918883456934692146009857254967415958770276246006058985824369768877511644064465795936559716583185275078371303798144104870567894698367662961403113570101653635411201099035216615518679722736221584047632288354773000878534495285510141523566148680020359910969426222656580099980774854781131534105914800356883877392109787979341468376754713481279909672367922897038161535797826368935072228707870164796029491496721958816178355757235010089204784560552416138509870872047224429884833976145159412143599267313049285233200008893860436348687647727414026948967617173938273960086150803153236207836144951728755776613115368898669747678028565939311475783030367968561177073801977070115865308442000982362444405095341490451970135310971193254518495001411523949699077016512218257905120992494412316192664908849844330961181631398977592958116983341306776851509212014150508962266314572008318868126124444416909152514499181788527875559040218202877097396536132756718227164414173099179250351689509941509832803465985878435920921358508264177885772048145624691723032234965416983175168122518559165804453262607392928611821238072467361515679854608254002414994947414079297968757605671975586695860576980755335288586898891042597248270665776538582988009351783457459279231419147916668899069164631975522101025072257459113374555366181358401577330803459735435838859337017175906686938592907619312596891606687162211731128242273899384080509192067951551525172175781836284051810679457997517097906949480975458172679711054386083581685241155142396862762660695160146478610951737990532980904599689206313745725831589844984897488899714761957178026625240148155855517982345524631249541511826246397937043634718929620819730638017528561088166095985384032823611249993448095251199043746689789444321236520264296925201551238301098133606334688505798006942875789567056434843582258319473474534275896711384106287294023958672257119944856374664035423509644855992970071766400601839994643825021421913965783825752334240133803032737295466828888913444220894341650223069363019813668698559197622690906284981116064488979808595838999396547037111667572673081273176750060631336034600172316463953110266926700384958907523201387904946000348838677073095411168927697610998992955135921221564206655419807243132442132398928546257039151181273807829722471968020425728861256776918632311758577512556126648881246719245570318747554500723386011640614992981905332199483782718417170191111898206071530588732525109124325718461928241564634429101881136056455824819655723556331790769646473634509909411785821636963482775295840373878281237089801369891031775720320572004680917404632610187382516647449952772682303483034563195406818199477533228884476989891114037337746984444667941926834419920583002789701099052822919371249197124518231337135550573317151064036182772226957757137997510523154628497188703341103467837807375654991459683729025570049921851360870801677649741075426262331025394164)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8478221253777206505101165086333056730793306500573692511076379449188273881994434648677953604531680]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 481 s18 13312 (Replay.Compact.unpack 481 13312 1739628427049370084146979696923316963432540220505234153976653615214988775860141844082000977586354509689378825667442318610060020507004446815374866517622490402957682901092842695362178244050897082761007401036413650101785456016649889068222739712202045841682819629699880526221891121834719094370036165605609391846023243822769681088401870881906467054347990622877065786944972232570280321725291718570016229398457489385263832167904908724005836270542568085820502910429111321563282365868112490528287314367796454782702048717687047082089980963434187505508551491027880588230688151136768682215250101189302819494078907108335301529434456666666999578729470605620487540711674097768528167515649476783509277677664786423999723781450158222819235469898686175333291731470596908072000446754353865257601598990733083165871833981259814482795575857494046361252361307444526746454203186909481562049747960813631609727184446196859911432095743930399832040443980352614039684768775656140170708764522438867770053951357613156061743000345908945616031995522707843478624622970010021026795111313883473505476462549571127629483624784689050435711121122707844142356645464757086475689839455448976137002473266591242790371422317113046230766592617223258504462817260318261311299421651750991988256450597268128695831529568768073703143994686078559272482488836749928032985283973376700987582982129292944764194095592660023451438568038633552143940939849657007869115823989565076743782431570318834017287332208938931663177933786673961386528869767130139462223711237359159425027446785506696084503323703048792472173868221217331504325869409848150462547987508888201347479152587476773205325782765735351403232470871835280441179714133242275359408741487683854203829848457288820350648025237787125708917088522527796628464843381667009111071262245706776430349028408310520004287760159659088935138052044813169319386013435406187842192641516071543235185745439924341223222425071650669022733148117249718067268658727731187175671354744581535766699889147123865342964906296357425437443686000512302652750306285325607707558688252577143396429033176715402186098202344210485324301062204895995750817508988720004750401909423500567190392636516239187274153402979493604517179874904628185084889345125376119471673068810113158509349115067752665574607924341714699271530808438038057181160593249632503418146455157352103130056745415200259275184647863255855213894259958761786965513220171171183046507115482815454736961873091867562023494286938916060434807684522101220942539736559652699801292552087100067697407148268873047019261042302363376256206279271895184440894228196278860336944614463611629399413676677046836432071329431434802070524181086244)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985213827285571631586614822325742482845138681864 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13792
  rw [show get s19 13792 = 32566525340634699967247370370985213827285571631586614822325742482845138681864 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985213827285571631586614822325742482845138681864)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985213827285571631586614822325742482845138681864 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985213827285571631586614822325742482845138681864 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b48,b49,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b48 b49 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
