import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4374789))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 13745036271623) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 79716807745545))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 4342037) (leaf 17044108140551)) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (leaf 4325655))) (.fork (.fork (leaf 4342039) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 708149458509379421723259224078) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428443107331) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 99513654485013) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 66528305684533)) (.fork (leaf 65424633258007) (leaf 66524279136309))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 70926620696633)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4309319) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 51132995624981) (leaf 64327672045589))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (leaf 4243797))) (.fork (.fork (leaf 4342101) (leaf 118205486719063)) (.fork (leaf 65426780905495) (leaf 846786653651262990050518417430)))) (.fork (.fork (.fork (leaf 4211031) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 48933972287513)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010329693)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 61030211084387)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (leaf 65428794531939))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (leaf 69826975227999)))) (.fork (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311895646339)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (leaf 92918464454789))) (.fork (.fork (leaf 110512261177481) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417976457) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4522389) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 102814740209691)) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4522401)) (.fork (leaf 4538785) (leaf 4571553))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 100617059360903))) (.fork (.fork (leaf 101717107876007) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (.fork (leaf 4571565) (leaf 96218744414351)) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 105015642841255))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 105015911211163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (leaf 141300197728417))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 132507191877839) (.fork (leaf 132505178595533) (leaf 114912858316945)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 133605092925651))) (.fork (.fork (leaf 119311441764563) (leaf 121510330671189)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (.fork (leaf 4407767) (leaf 4522455)) (.fork (leaf 4587991) (leaf 136903762043093))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 121510733455565))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4522461) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134705544192197)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (.fork (leaf 4506095) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4522485) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (leaf 141304224768221))) (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (leaf 4555265))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1728595)) (.fork (leaf 1794139) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 118207231483921) (leaf 137998441078801))) (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13691412556) (leaf 13825630286))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (leaf 136353133035596)))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 138552827412566))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787)))) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531)))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2629667))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481635)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 28791128110)))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 26912129076))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 18859163712) (leaf 19261816896)) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22885695552)) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 29328146496) (.fork (leaf 30938759232) (leaf 31609847872)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 14 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 25301712972) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 25301729358) (leaf 26912342094)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (leaf 29462478926))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 25301778516)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 30938939478))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18859556976)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 22886088816) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 33355071600) (leaf 34160377968)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 23691460728))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 28925952120)))) (.fork (.fork (.fork (leaf 29328605304) (leaf 30939218040)) (.fork (leaf 31073435768) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18859655292)) (.fork (leaf 20336050300) (leaf 20738703484))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4374789))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 13745036271623) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 79716807745545))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 4342037) (leaf 17044108140551)) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (leaf 4325655))) (.fork (.fork (leaf 4342039) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 708149458509379421723259224078) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428443107331) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 99513654485013) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 66528305684533)) (.fork (leaf 65424633258007) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 70926620696633)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 69823350956091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4309319) (.fork (leaf 4391239) (leaf 812149115899509319876720754696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 51132995624981) (leaf 64327672045589))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (leaf 4243797))) (.fork (.fork (leaf 4342101) (leaf 118205486719063)) (.fork (leaf 65426780905495) (leaf 846786653651262990050518417430)))) (.fork (.fork (.fork (leaf 4211031) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 48933972287513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010329693)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 61030211084387)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (leaf 65428794531939))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))))) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (leaf 69826975227999)))) (.fork (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311895646339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (leaf 92918464454789))) (.fork (.fork (leaf 110512261177481) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520417976457) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4522389) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 102814740209691)) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4522401)) (.fork (leaf 4538785) (leaf 4571553))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 100617059360903))) (.fork (.fork (leaf 101717107876007) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (.fork (leaf 4571565) (leaf 96218744414351)) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 105015642841255))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 105015911211163))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (leaf 141300197728417))))) (.fork (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 132507191877839) (.fork (leaf 132505178595533) (leaf 114912858316945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 133605092925651))) (.fork (.fork (leaf 119311441764563) (leaf 121510330671189)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (.fork (leaf 4407767) (leaf 4522455)) (.fork (leaf 4587991) (leaf 136903762043093))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4522461) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (.fork (leaf 4506095) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4522485) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (leaf 141304224768221))) (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (leaf 4555265))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1728595)) (.fork (leaf 1794139) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 118207231483921) (leaf 137998441078801))) (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (leaf 136353133035596)))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787)))) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531)))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2629667))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481635)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 28791128110)))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 26912129076))))) (.fork (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 18859163712) (leaf 19261816896)) (.fork (leaf 20335558720) (leaf 21543518272)))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22885695552)) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 29328146496) (.fork (leaf 30938759232) (leaf 31609847872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))))) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 25301712972) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 25301729358) (leaf 26912342094)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (leaf 29462478926))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 25301778516)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 30938939478))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18859556976)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 22886088816) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 33355071600) (leaf 34160377968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 23691460728))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 28925952120)))) (.fork (.fork (.fork (leaf 29328605304) (leaf 30939218040)) (.fork (leaf 31073435768) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18859655292)) (.fork (leaf 20336050300) (leaf 20738703484))))) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,256322381096642822933975041,37193103907136902041603,43893531317140859200334999466348549,513829190448619188720341000,186104251986539797038821883895200616519,43974660955555465882030788471492680,22717804197570936019325552790081610,43567507215594198805125342282715216,4536095224758256227553485590620,32886730854116157514563312765433374896712696565860,40161567950068951842328705229721718,13738239170499473369203402596375472641592135884,43567269502090665129625028923592910,252573765581478272060221599536183152848,3169205089899514502266808701137,34400878286054996355003299541553364,140940972245,145237709014,143085244631,2439314167801031911181859215795346656301276,281815159004971260743622292214492958942,337644439194149424428049649083057311969,41216362200273177183272971102195940,337644682622678749505226878858565652711,147387617512,233962301564954217193286210091148644586,42269670743487100654289191162679532,3347527697054309484932488564978,146311647475,281811264772426257750606996552715342069,139864215798,1287211731688800043706501192404475069912759643485245688,2991094064391856910206391095548,37929982867170267762945,249914984615784381850534671952799076611,212692057929625910616795628322530791712,329668097554835392535778668967513035052,25962752094399687139706233443357021,265862232723678548598829126245079847264,34401264525765547754731697400451467,186104252075671479867369263687937560975,43162096766047774152942870219264400,186104251986539797038821883895201075601,2308641084901010426155525582032168899842450,751328401830199965595201289394025873053751355124289939,43242750948432238402841872903016853,144701559192,329669314608361220000863092695000158617,285803329997958015855437189731939979675,30830530399284353119650688324735388,252567355894381476621443718037472711070,281816538773338266188432059822844940703,112104977631986408599826481781893254448628626171846095284141461189983704647244746054704499090313220512,105543225457625436886835821018578853699847338983533432147342352395698584790971884646257108466495426978,289791500574972739693747890257252716963,297767842154862020708585894520412967334,25962722349988821341376621411570089,265862395022569459364472591800288678315,32454242362093741088905258800255406,2341300877963929563555027474510490168103343,25962752089568706389893164498194865,309095864624435810218684685787350510963515594695186629626529883138515558968756295455947738818395295987321911282274739,40242836246231324739646833957540276,2341300878207387803441047987334787848638904,25962682735907564155164629111148986,37321971159045143031472553543995836,4437082994599965164110731022781,37731098487516112014260693198220910214080937568035787930250250932739014649126805254460146083277100702358743847359,2341300881777161219535163002771723456516544,34887794776707811614253449079099842,25962752089563983807211123655053764,3832945277721217217411500282312,4952060006904763897976056320457,329669071219445976475389449755034128842,281815158995077412869076037362729095627,42594189297145527381072347183256013,281815565128544398711162796566763540943,35374632025900666463176820036080081,110464539588396165534929327188489731014587460565349745376346187622447100341338235640610232277974946258,536913062948741953542428650668128633850214041155893014473816890335838959419193557077316536458601246175582898241704408,329669314529129430118844100839923421658,152295709699862316770298056123218010384271335568875847975943199107711330148858545005159702625363202523,44542568424457712653901311507501533,200727545010123037155373195676716569054,212692057454248473050364196373801210336,41945152189828673927506035142103521,372204367044940739490769006057225261540,38133366589275718217158620500136422,30830976061325863755319076650914281,329668097554835392831448998308226798059,34400779250852148744550678072136173,200727545010068633427437175704557556207,150108458975079304845925553896100389018918166137982635539517428501301377149659169081936189448340148721,305741993383089884747231710163694391795,11280364530980378038400388012060403033425221266563219853814,30830530399284353119650679734309368,2911758290802529200292499755513,2373977959347879584934389398718513078211068,3941850149484205748954369036797,4476666848432088471460024291838,249914984625695158228834928901411836415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3819271551425330909557779275316746141142586422278502840526675039560629259158710131365185743426833542477744802313305510773231829410415110617053716565631654076313957334902064279053968936095287108244622777084348069383582400843851946885729573660310196854607685934587254717536155692064998399295622642125258151004214317182589194749286814343525143799618851289730406222097185436156513682624992056377903427342757730410458494233346830553352797677004517048301453401896814256575900732675399411343445504927974025264589587575988889376900215474982307594383764624455723036580293896923450095214928600975489787439160125904711542635836381110424331953995394069953307631698268579363590493920342590303258598597291907697770080661300757344684871866758916452049424391413094222300177053126420924859226890275279980961635671834850403050590153489000204657552989932781963945915646236657249252675907916307134245282197709171109865523417471194237432135242698309042021961661934415587815145633872527364079531344658305816684176557232147278633802581367539914094191854804274549854528826078671462722747057162969341851218661831015613836989901417481494745842320670299868423767965167490856600075172562638021012508310295687642548410186367762261845847704583435411093726533673618490915302149969057006678329164547389724431686579395407865968331369388468061030468606281695550258762707970123209200136362791043554141886405037253899687124295829718785043613844804744899549489924952131200909572667489879315528957029499150296056885136947493971145538222534477796426634439090774906407770858447343922988635850264249657016434574799315302497390650310850835542883608118017726559370445251331968971388780628946819334672998696016790724997860981958355805094773447108443053418954641435458934743643417992253070321428586166542150653806875823249138698972772282452967489402615910818768798287668385994016643456532080544562560440626198328670052059108603895598883209526500791735489347558563899998805046883757267338024759209045371509755216681469558407708217678498273402434845419844617082460132875553313831862227939921827568698273979366340848460807341882744835250033713681212202863547154065266516069773882640496263104916909242872370150287674572448732080839524500433200724437503296859416778726672715305647781385093673676598974197336418626233339603882491587343348068646616359038499124882853726240291191009384274790799301956417489423044119842463300618808392077779069879565749667563141246159721706851461613604396843445984866482295495770976283438389240747181999734869133615244607470033245895537903813855072972850330951372608687594438123637881878293244440127080460533379919537253681422641145003119364484846463931132358220348854668117743203788933093711685034877286311220279313353038676555344569528147696651107309153913217800843504973834356646273243874625225598741470990485856721660410148513596216009120151735894145041533852635653134358880046197977796528388929489217364618442910487332260369503498482341096532797072812769878198053774294248857806118737325232625160543724580762715900033600080692725514423474031000922997772423181580900173246348603280868726794380448361986856127023900247717216694730311937459629292053243551126914986726452442107047703042460890850987991710206029639578572327390479191008613387032293023601106737638930525017526914048735590679512799866889767658602344671290898446901420196171324207492362047760175506325450856952728411704910)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2674044785497858175912212894210,904031575804392245143645056591249485087655456158093828,249905249059177049409469909313231000070,265862475865002157194043504385235358221,37731281980843859673048447824803324791956671181821691676545917378014371020063870463575911858242044806195529421330,289791419692923541869961864077247123988,30506011848043778158188776342065688,10544838503802665154547823053070619421558557720623975764511,34401264537855543892709526683783714,42837340469862738669863241236419110,43486615319706200879726026239840808,150928677996884870257438396313231033683647383570200616030698889453760370383033668691921857982472426029,44461359499843887198057040104985136,45110396607160740651623352146137651,45110475893359959425771834543510070,45434994447018386152554990564086327,138791064120,138792374841,138790015546,138790277691,138790801980,138791850557,138792243774,138793685567,41944676733798531495709248820712000,41944914447302065171209562179834433,139867361858,139865526851,139866051140,139867099717,145239020102,145236660807,145238626888,145239806537,147921208250296292921553051668982767653564996707089423103091657894891424150459793158712676271317094986,147921208250308228861426205750944304306286775602722448930613454869946685009134526797489527364065727051,146312172111,146312434256,146313744977,44218049870799285927118155486925394,140939399763,142013076052,142013141589,42918232394773811676058716882440790,143087669847,143085310552,143086883417,143085179482,143086752347,143087276636,43242988661935772078342186262139485,144159052382,144160363104,147385389665,147384996450,147385913955,147387093605,148457951846,148461097575,148458738280,148459655785,148459917931,148461032044,151202084337470810808111805009659199701594750853429241757730313804506353649258857043547946036851675757,44867086978116139380684467528077934,149531693680,149532217969,149533659763,152295709699874252710171210205179547036993114464508873803464996082766591007533278643936553718111834740,150607008373,150605435510,150606221943,150605959800,153389335062253822732484307236776821066947920284322454194156084410916306648458232966771459213874729595,153389335062265758672357461318738357719669699179955480021677881385971567507132966605548310306623361660,43567923175537542188611362084786814,42270086674409139736314939791774335,127618707009229721599696304928916443776,44217594224227918884573400583508609,44542112777886345611356556604084866,45191149885203199064922868645237379,45515668438861625791706024665813636,167498630502384936122017563281205629573,44461220852975272587126889360790150,43812342201985809133755960339600007,44461379309302662587322272380752520,45110416416619516040888584421905034,44217990394058842542234905365320332,44867027501375695995801217406472845,45516064608692549449367529447625358,156864157617871972998593020418441286287,164843419934070030979772996301038031504,159526507950930367488157768059916391057,156864482255270293048355539223127790226,167501875925639862725580610421598851731,45435014256477161523720047385776788,45110495702818734796936891365200533,25963197756440607443559670334100118,37159692081219635016118158491751063,5031294213900534324130001359512,30830976061325863755319075576124057,40242806545342526425211840545428122,37322020676646271670718814619046555,32291636424574613711617968346075804,3169281252668908119266956415645,3169281252668872081673844429470,4437086614293784211702045217439,4437010451524426632295009489568,3723878398533908730527935632033,3723878398533872701730916668066,3723878398533908756916214698659,5070913132336810622118589895332,5070913132336882697304813867685,5070913132336882697309109883558,4952064843050818288247934423719,3723878398533908756920510714538,2753282622960706511864854680236,2733473164185317259833700913837,3723878398533908756920509665966,3248480404358026903089242706607,3248480404358026903088705835696,3347527697054273456135469601457,4714380351965818014969986159282,4991675297235325671585865274036,4991683760158820886948710453941,215350837716757361802056450171237143222,4892646137688395506226247963319,4120135278462438794664872776376,4833217762395335503453115126457,4892646137836059539611007259322,3684259480983130226464554357435,4437086614293820249297305211580,4437086614293820249295157203645,3169281252668908119269104423614,3248480404358026903089244672703,3248461060364195340917863092928,3248480403177309174984658391745,3248480404357900795702069695170,28559851264043388645279596993843907,281816538773338265745710202053815702213,36348613544294680262278551577203398,3169272794910591342927906902727,25962722379003041012127721604518600,41216391921713714539212265485669065,34401264525766285732600836907078346,3723877190198438993646546850507,37731171899637729434181243436895703792051964430900741330793991338730899708697845039702274527065984959504674755277,37731098460639175007965983715164921985440021168742343987127250274451998616581921531541359296499177894285790352078,265862475865004575045682733644121641680,30506011848043777960030392737829585,30506011848043777960030395153748690,35374939035030261663501614721929940,2341300877963929563555027906908830953804502,9926824247185446047347720873724605241311807250842489782065386849738282635941401008602436531818661495945597656,30506011845625926320801142173078233,36347989618887365047954577283879644,285803330275256584802972368094839116509,163707095676245912167820605346989001079831575925475,36347989610424589072672802137445092,157130338340923956260304210153492876997173915685607,30506011840787714159041206554366697,2814898823222011153470953464510555282019050,30830530399283615249872336041448172,372203474579307724337596985681841820398,212690516020836410021178806148493480690,163707095806914341065460975316924850280854010991350,36348613544294680244246560344675063,149835119494091163485172927422449540267069681811090229452750406616261865376798360519529546945682772730,3961659608259324773984574411515,36348613544293942338457013966607101,285799435537612702230394078295844393726,233962301564954217193286221088143971072,253903155390880393487528392235268412161,18724284065216531095273963285739358040398916059311431340171556729831805705456494938067944365396739,265862475865002155865607695309296112388,32453885830526723783090145503744774,281816538684205374434173162794622653193,37159860451945310204367207345001227,4605855944779996268820952567980432591803218314318938150740667496347098268678919785814564929276350842350113550,18457285685726417334974585572468164026073577994016849743928176528854028239733914869315074104529680,233962301564951795799655930503409701650,281815159004974888111430989679873495827,372204042546194121397460360335843201813,32453905642403350847595833979310870,372203474559489802933572223882201469720,265862476172013705378482625205320028953,285800814810803691075644055784470811418,5031294214637899650934769095452,110464539588396165534929327189041870722330705668344525845328349658643189059111866565023234215878890270,36348613616830967308897256181633824,36348613616830967416983647238525730,46826839702944776074259020208796829101930893521090981702463574285910283046,36348613544294680244259755021210407,5467043063247482092334091997993,30506011840789780032247875438809898,212690516020836418285482280756957942571,36348613544294532688325962169226029,34401432955729326045929113350574897,337644682622688423272516633379289797426,22897771212524995812990486775280760087287006106322675168784593258860010663822698931644913619906480796338088218531547767207967920474592058,40242836246231619401088478442165053,30830520495764334128664042811560767,329669071219445975590504187168913101633,329669071219445975590522201567422583619,11330096293040006539402480719477573655202960196,3723877189607836898926196953925,5476929649892202222477537252166,37731098487519666563699072272045032333964446442088053502663401925972161701633990244091886229702476308757810549576,156864157617870762744337563727712850761,44867176101329992963947236874851146,44866938387828230500183356050051915,5358087406120805716087221326669,397739251164516792961962832,19148842992262549350840910433325905,4624255447016667808675142619073820532069193723395358670664066992828741251214354167715309613678703344075182932,52093929536524157817688,147926214579926594973713207258867331182884422117796003450505699239534555662385476507132350723877802841,19148843016445345784024781799428956,26449272401930184010181749831209821,28559851264039846780347651235779423,289791500574969112473386972039515607904,2814900155290158316873581431276759979201377,343615741612568149783125404800753406818,159521477319078196647846131822777865061,289791500535351403996074101564446774119,149835052634493364598794161419635644711103540700140174779879341196721280458176711581217693701096903529,3971604240612295381216374362987,3262541932809333280468878842346434647481969729459209328532790415004528,281816538773338266188432064228407645041,249905249059174629048298761330619093876,269408099157023010857464874322448136472502234062623606,337644682622696886934710375181049500535,3836087548218650282393803440915119821295817593,25962128096455789640779783964758907,285803329829580036330057194135986017149,36347989618887069809970807240135551,150108458975079304845925553896431767219833899969105273119623715647417863708127985759390847570381935488,289786957275600186021736869247859725186,36348583901434321181318742463746948,212686865177196978851373818865549480839,200727545634048443732645679314963469193,181245383063859461870383145730450198027520330601356,2373936748168258671530386697252357323494285,25962752096817538850997489246409615,35374384433056663080426609337602961,10794834846150292915268020629002363708123714450,30506011845625926320801133582128020,281816538773349146078086733716388058005,22717804237470210811408947867816854,354244615769565360657607717522465985432,36348613544293647100473243922863002,3723877189608053087101741962140,372203474579310141894088338353777873822,4421602406377554132421729023018869611499729451994038833966577172452257,37731098474077643461028732916838994823949283580665207095901243981801576601352347811113100184439258387270029054883,1287202962679106736687261877917840783126101621098419114,305742967166545125882749791263095395244,11240925983341441521007394059237973753093755822,1377018814961397298710094143134070100016189727008232367,3723878398533908730527935534002,30506011848043778176200975827375027,252563705030939839788697532302248219572,353584951561122601090581810463697343414,186104251956814728986137381747525161911,99640555960142467707419937048280584291007287312212905751221178,22717804197571231167230731606037437,305741506674584039602324779197553578943,4277160454942816014238600032054619480188098549211631811565104563951261304744283388362626079354929056825921675343822623689,200727545634088345368512906759765169098,22717893406639481377218565876487117,34401264526974473574346300805321678,350936555684355638941192705867319153616,329669314647975301553575556216891380689,36348613611995264102518327780742098,41216391921714895004714603023602643,4437086614293820233901189403604,354245183993957794326849152608494523350,24502874167286566609022247913329624,85508105368150102447628187303475393256966192436186,372202663164052316589805480618274984924,289791906767859638938543304787067802590,329669314529122172874523561740882940895,212690516020836410021178788556307436512,43484089617517742749910672974078077134029203805156,181245382982185712283525437601411127642498677511141,36348583891762914624417102766183401,37321971167507476194809173950993387,2504641069548526305335372002714241869419501,149835052634493364720270259970438794867888992194121117696844883699002850107738441939010263543368684527,212690516010925636152086164764332397552,329669314529091949433362871076364227569,289791500574969112473224703885473125363,281816538684202956582497904731738084340,281811994919364948582176132473665360886,305742966938749651101484358611524523001,265862476172014913714006429475520648187,34401432877147376757435356195066877,233962301564917944991317048532981879807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 106807482781447243395535255450924545209315051996323767738654519887367453824764491320483037707417225313202026704595100808376170493300305269985034788523744956068881332654446740283169032052856938792748978131167423044855437514565692993020992594962790021922033020679355888541455219669891724331431005145682063758505275400435688186723375995735620415996324204358213112198076890650126097473006618409068901964029802121537514829413309193190733568505382795828024256984744598756582977722385979806282132243197336860678229408959575144826257350639869433157318334392374419497134392067075859256161384635306473774681541902539858871348017012134796191451041908329866542094371110491261096864838305333139718848421238415532681458668858385061457507468704539238417097245065850609858692687671572213739472237432818583295305155115493591547770550046978766772990862678578551676277046601724402655649062820624889924756047364483373323146487777424255142501833421437733354665656590990544852934044242929846398205076718677045372416062663815866811874915474378931117568886518696731817237012727153938808070238302660396005864875464763408459202407142830449858504974950442274162798220268672992225560731897073621722724210812543343666873264349526219104116945675917851389513655594514127610835906001320270069454687848838674293489370543566163024540871893093846378404661866390188466651994024832838769017586262335560785635637409229686249924069732755551073093423917598017303293435965087343733236244746031907349315271420769835140115429447543674820099916949177214573889461244540199094602535317845553478425087426883151641077353140781850253179275003535585645925455044516960604324855717338892070740215244185417772381586841380541580236705015105269296705561854696189618196581764903626095798224548171349648514212784870504666409444229036281477742391290771174726245283172527612237714634744308951285603357737763677610743018433116470635837265442240204165132210891723920662399448085146567263810450553266757106747599424798094801319499313266913598731832196971808026526632549856636146838932603689910639279438878870570344682846789478599841300849559998627971185003457870842155630635036084563764716151399188140405998112913124030990445536144481047142102406157174500681049178975944015272879468993805337539471886495386314688062735993196880427372826303165929492208939238695422161062757193135534530618580696937915460347918931989282219215822664854516101284444273217325812736022571826159202584271678473549609422530432890336442848538149577370098399337754469474748980750806244868627309713968375697991973724249357119586333503674940151608042996472723479608362558213641346882883282982447373014722042045395787625925260172018996869453546436365719416835361547520522387549418181342069181879472439528315809968076870089732226631992737560680322031863088189191846802955963459284257793995417143484364621726346797798831679828391184212421273369720779022384380074886192447980791527105848696379095883841022973330132373540588258666752237216851427497870561525263344451395798242159762780004970411133140819515967259760852949718694015115827610772270456884209047320326188134181289581031046799401494735648726046966016568160730699058966626892587735625532879541986836734397454386531369309528039507445551209232248042052546303744587420261665454906745548056919256457727142767791707501906893351812961246894087826923165923012266425573553418240953871936728163741316126957680202370930111927455570553887805103808823202087907386920022256604213418281361413528065241586702753641011421412676736708077950030548026844362942650015995606151018678191532564584841071476462649013581271306592941197758570493795745856051188913858902763067679153035854062951055168243182837236085358001672925319434238616767798305448993105128441324584264201711246561971585715490518045634888267240663144541707535188287435043327573345555699109781335975494283372143294148840011182411893955814589071152239697580885955338156179493731101133863857998594900654189727461596727438684985388935573741599730847031266637446522199212175985905308352324065208343399480764124669185278654352553725616601630093591642819815360395907860766965707195839481334549154756649525175497678854505827144482279437041233881853141264294713125262168476691366284667389653316185528850317302683912375536)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40242836246227044608562604036068355,34401432955729326045929121403638790,214361554361902395246428485063059922373668348111000033255263935156170374600618358126449677,167502038204720104756529083238304879631,25962752021862366931282220647486485,4437082995780556760637812773934,186104252313359598467265745456709964847,291120890849837898483404235236615853104,35537218124944732582975341588059186,233962301564954213651421278132237014068,36347989616469661018706706166715445,30506011848043777960030392468411446,30506011845625926320768148233294943,2177945402286097666895687446139895498151008,34401264537855543892709500912964707,40891804034951640327678826399929446,28559851261621995177147189905331313,26286993318060046896767398479762546,4605846980058493042964597621480093015800783834074993162491119418268066237375722843205732335998434801548563571,309093158809774546958275866881835078310290261336550276084851574149612129816411963383541331480075961132284055621768309,253903155390880393487528398838243988635,4398391811676442784800362816102999065290776443418036719672323114020612685054902914694992195786304542647766026774047921362,329669314529122176121204561909292471507,904040344814216246511890287541567807235314452946588972,2308629781919647840565619933301245562066221,40242836246230291289558373325346095,3169272790188170816862733473073,329668097535028352350492895297073059122,2896650335486922270927977336381814061733172,281815889647099267244372945263656178997,25962722349988821341376621411341622,265865153450081387399248813215248291129,40242766921589419978316412020593979,309095864624435810218684685787350510963515595026564830542263714261153139075043441572434297287211973441980033324062012,265862475835275876673440246468148991294,11062503686205093260427672151650747025093367103,289792231296310772607553017854593471808,40242806545342525866765486751487298,212690516010925636151978058582066206019,30505942510100885079679265815663940,3723874771756197643273661879623,2341300881452504015382672551962631566988616,2341300879343272075559443289259857728181577,2532113322402114557902941835997742881879806403303235578066814942002165160805324214107399736681273861706857091189279855946,35374939035030261663501588951110987,285803573386873259675482277098955412812,351586728002387962581041538487933834604,124841914806490628605630346407411156850119635999013618688255644233977088365524142726616430,30506011848043777960030401059362159,150928677996884870682419457615441664376257556980970973995319568519901574151759182801907387247138477425,36348613616830967290882857672152444,200727545178482882498184913062997464445,13470597561009150779865771253335516076518249854,233962301564954213651421278147269629318,28559851377683301132772476497958281,133427139978,8440637147305223164397127455234459141977604284738117449312186967039524365520864665572631343254564099322582411,1030351761583960281857444195317569006127031839657343951035696004527186905012281571045021478446059014100364,265862476172035466043487901105787508111,4536115777825355249546074101136,27422946905149826026989546490664338,37159692092101738334143883918808467,484814970777868088527394196,19148456740462739592814643741037973,21905774882800077508576728058008982,23853123972658047144816119916893591,36672854840491326993900825301063064,40242687689799242252896064964662681,4437086614293694133112160032154,25963197755239945819331059543709083,4437010451524300507314308257182,4437086614293658086721343985055,40242806535670677038394628600501666,4437082994599965161911707768227,3723877189607836879129082041764,32453915507237153225034192329905573,30994037522091017821621812698256806,5546266388730122256313482352039,5506652307472990087516710376872,5159845313771883211573554451882,5427395123654208079483262866859,5397655544949697129464526443948,5556111869978225804651614344621,5516497788721093635854842369454,5437269626206829298261298419120,5318272621038750063339484911025,305742966998171982208312261200453178803,34401432943640363051731204000978357,3723874771756197669658719720886,3723877189607836898917606004151,281816538684205374286563181407927276984,265862475855098636879760462186579236281,20446610168748161147707222080230842,19983776343617473274591194992452153018038883771,15577821583894428108483968178263484,19983776327666737325172204517606521071232882109,562238274509276888283625457553644082853091142821947167475751051330081959546578589148501026516533095732670,30506011848043777959997407119578559,35374988619123491063346348387079616,265862476172011286936547585587996530113,4605846983339803047326546908208622111079644341075201843568881757743164430462677504623154672952546266624857538,1377018814961397311337922372282001047773227418799969731,5308116408388396331776202835703656451886126533,12163153803728328577565910284213934884717501319787528328646,82974010016123580848222048596028582100777518804273195659627616101818032682853361448637130235842320272238953928135,1287211731421223773748432406832740116984855020166190536,1287211731688832716795413882423629771671471279035389385,7798462018418482416143713101129187046320643273592982079350952431886212435121587599402573544845931978680997322,48552154674371923908045,217345493780361115099360778551940847414271085015784119559906719017529331582693558379648462,211377614943443675393496191574178997333065611206215946950621151294811417618543157873251791,55635704398676391728592,27422946905149825990960749471700433,43893452080509369971880380652950994,44867007741484650152229848714679763,44866938387828230500183354170774996,44867176101329992963947234995574229,44461359499843887198057044671305174,45110396607160740651623356712457687,3169280052007283877461758481880,5546251880586926886283386459609,10794834846150292915268020629002363706244437466,168090530201500326967235255770181145508164921726427,16772077008469367557939073700137227937635112412,218001829662719371528303426259027858909,2373971973440353332822661843203198518171103,388070205934956382462776802,265865153430275555696502343447651554788,30506011840789337598651277476894182,147921208250296292921553051669535001737578028579403986560084302477133383902963256310684024468824430055,5279133646005376947520297604586,8444846456340942566706290471447655236874446848101298996123926520025994240600091516138865291990507,186104252313359593744520944820638881261,838184349303914515473806082220227423812028689044084206,2836678226448540278506616363211524785903087,2989201167175623515244817310384571209029104,281815159450642974103518793608595772913,126048701059518102169369132878682224958692055051067938469760083335423572822529220393425054924167484926,343642838931603264327225717583891207679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9620327811425628701620498683834187447841233713588108249791569198787391050970772171290748306541847041038059337463153343536014716238723607206641397910683672447181622196474037428314896852413924034939537648506631892362896191062102294225825295834396996561593986305760330297924890475172485134578856488097430528202890255362687318854622883525377884310432322118592034683767295597418050248848488460820102372349259621959090228530227105966037000349950830109560392033712509812821649606592718259468123847366677015330998717147798504778881322065568526099026707897490328136691511928851608925138217217340986610439823660041120710200270990249887633987367988501389991805930747907714913012156659166077130318676404786914768167446919464156943880483051935660274597362879377122224462998112936612096676311142053808868932199358715509212438721632047286913069575883943615251271281982261421807555058993140190209735534718014524950086437000478980622431930970410772383811542988356467371968652763820381210705969065348718562933717893505085859023802961044843165082915327443447019977386091837433409865674994641635733704884086579762459670138165514152424186994921189479129063563265998092947141493581759390381141685192150019947991149981294234548665813569516556240928558296274535523756243016475377475139540547333630800135864897716746598739558538337220773162174021857038376693739555260525167319784775112282325195448873349040499195658633603260443400520435295258014535795753115062891901902689074646900105615919789247003706659553395589960212670545683598327909523750309225952168937888305113916621067173852911637300823007997777155043741236760454158367379617783821134386243363599431233303860340345056031618322975385068494247644250557455255917193047777044398811786958691555961175840959076584184438005724563888288389022632501377396779022294542787810089842903912928736650359698323010638738949282669060016450642379827933538694515514571286836723693947791126361026382538812179333918663110206279088084727818540597541586101259868718941172247693467196765631407516551239924978030111844536706090662639417242922580602409381498805947943709039548404206718966910107666159222228507538059549685583729632774535412399606310292348915060943418534967940035957650562153400782311693813218263451813342246667177506430298333765672299566183791449599514188128717798205881808275014997923077687175979263859726545365076913153731192433829712853582102670955808753200729962965587888522689595794340388787780790574473959808014393338515204688190738591936144510305065345661629666951979197805163964334972643203292625631435052418172688864826130116096943657927756145336733165725135688355517527548626962905952104000971238642369682567366660187647371903788118898217435952014626060026105651941380444255021886674716608800979971114921770563080256892564511120127378884701026549182762690458436240173909734359749854894514492472037576931818030147031448226580973195868036138387893293358080117144502924143054767920006206915909865937144846598483442883062890136933231733424562308097903245911540411119200107476009785143255978428950657934173332522553633024406697312177199110587080542023768389764469580428077680163884708726683359076319111542420903073747731351581466135785380695488184102737919132743671755230765162724829517504033291443503302401325514635720225735825480295002292875313850014493979501425658683644235555795387824974140180183039397087904697620719832180797599041467979136303761291018546067375549196543002292888333917769213261843612799167652005610369967991829129429289909319780610)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41948588736767976602444545603507712,186104252313341461628114156462893438466,30506011848043777960028198278010371,3723878398533908756912188167685,30506011845625926572969730588186119,20562811661017478348625540043866176168556402196,8459157600679753671384345086230692650668182616153763391150313566996354348170601434770221189538172707881096731,1022704966094808304718000804307251872634156565560537935057410360626803380722749501688800646684,1878272013430846829216609154761501196268374680365157914394776784763690473297079542680730244647,43162691002646103399053719096464938,289786876145961771415217476801295685163,45617381099067887196261944875198615945786256714821258615997841971716220919671040561745439827063905596642920091409797138388524,43567457716127399983701145887610426,124841914806471630361656490801608394051286466229169645499545095024344134096092043301131835,15386804325570516242316237369400273263205532936946692493629927094036098526882275891503467063973477,306417559684074933985653222376945260137,1878272011912781006775590289112841325164517946211334748462705454949152749268595550798683608692,69296942017052587818053655457843174747456157678263522229523480422867250598457839898620626302180875863966905538266,2989346717722311419868467901540925975238443,69296061313588149359986279216922361921583190127728711425022318973096214130698170457167629216708906556314311825247,27988434038024954595790167413076414576330255849269165111277999102511847454113065113448,41948588727095536883750793464878956,69296942017052587317447990201508395221582834612604226853372855980313200493640496194380327795070336633157976889212,2510080932200173278900439262844492977543054,69296006240500581719939422916097715982846525381414364267333061323937316916334202838136583565820202105366838253498,94320911048345751358480698683568220143661280294680758637583745242501295365883791792003784743177623977003137865090156710751050833561412258570458586257407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 940464251029841664482575025770093295382962797954435758115138342256906533114561284716014094495595193340939124319986344153816867846800941686035467932401011087456401698448154487222042280666189583097728884785377597813165610178500313576805114253639976047544810269799120451360157575084956160328879788461686998515958548018606768890158990762462597611920520713715394623793198768230531371349214992041873279843122679785651815121144833827763106133695105076437088371272251242283826444676367869737758680477496387068803492376759489206516070295261240329659303172605999555723577028382552171023371094242312250714677927538330305877128988217776453361917581027208644441567255874167303247229117093099501241124015407900956015488305576771605416753686608205517403144546241992052423361378882428124375033251578148234338020257443711830866220921181777091549098469868683718152775037292182418112725812111396371745739502812723431957263855899452716958651267204954259438609291204051718066347069725221513082954432552496131496731968643022241332492256587828627391158145448832158313156453079929155106965691986552250753960081464704830290304929839034317643929695736627921851084991981724204207601978526084456434836636670844370441120594563462881439761347807976854333519420766505375390643148155125110537726920715272017034525412085587904051237292207680663147170518092244944309300730450018238136076523818536096195039011103001927056037346179321237503429080266208465635185185735206275690685630720572453540134630828947164274017580587174001710506392132049123145740596316492143830921274568265441249587451963257271065161517294805397675919603323341021560365871737740594088056395472031324805030003842909841724268618736875109494861504431843993652710023149405414819372415502756733821703662869268176752590577879904168154374483640300740055876497662469916168572894921835780979288165101921201493994086943058769760055180637522461292135658174608954293474675423649668003582304458468411016442080094144147378421054706100366140439324495521634043851405808380516507089496200115929771578271956508897386417337053535124790712574605482527227189796226345439613014242108381380405547931555013574506848206549157348487769594916361815391806156198199185200697188438971310867207159057606498720474412464728892422108828661615366424142705757951479597910152270087758171156255449851797839155764726612078478968315110711691400634101917263337915976357103051321461779668192618921485309667491211726671396033149837746671137673791829775357989038943682598627278189243007285633961575095412249822033312512640747130743228837316698622831648491865494307562747119843991315714879713332500078694743672602680663237961497316402856107552431469319097741433494044214847376400563450086814673272875037130824871120031842930695953679122976211278298788769193883633212209780309489139006396428106804311378508782465095870905602734754935087124711260)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8377999082248912391754453693136507202271933125362768425362967516977727897049322958398089778206780,8378056120748887347975968385774251263766894925815184801346098493229407702800677139888869567404169,8377999082249398222039911646793794624930068554983839248871288607436479378723595592461532214892682,8444846456340942566711718225630654433534926738023581241804548550557196142039441090389236219943051,8377999082249398177548609504416024473097215738413493550684202001443723651437817888246592581703820,8444846456340942566679150596199304127692852274867109913592514025639215104466026070962567440537741,1022711929409460687063131654807942486240723982706336605075140863966189543039375034996981799054,1030865046547162729274626991384061467093330860842508323554859830403375999833398507155470719119,1022711928802354412592072297938097663529527850596662438479215132581948990765902300622143395984,8440637147305223164403095698321793874007669669114986828803187436300374860406310468010176083263267975805573265,8377999082249276716296776747496358745490909115176057124331462907952444789078979769115805112637586,8378031676317171319317927239260851205904889633800887107772118135321221985548276177335267487422611,1022704966094615595922689972646775964068144719121744346502784711198538016710628610910070806676,8440637147305223164403095698366258036274799088157638087046523592916030534517916444601327795522306617587308693,1022709939630847824860130765549084422251483854221131705921236221797328867966660913562177542294,1022709939995098242152454966346483529780893649216582988243512382032043694792705467038154135703,8378007231885455231359861287753536149255510436161869868850937386821347555769848251130553928816792,8378007231885455349943626530859010139357735369594037486512162582710604422685041702083064140437657,135617922992672959239844252624612515925940521813177272857669333068591697109923901733428406989737466010,895966529906862859106552860909208193132551516905595830757512480197905754044208744829896532820682105952411,9101164750077762618104251330744630080070504150284053673491823625235621599560869465956570731660012022175406236,125775294731143934538796492279365269872435559610206152481822192564781154844476484612686047000474196125,8440637147305223164399614435711389529779711412420610341165820399860449100495833196763075679043218883958577310,566463966369174713549766012880687990609889775714959683773544683910506630309885057184245824466965323055288306979313823,109370914238232844402412272466270363117680643089634518280491765912678146169408095886600950502792894624,1137859509208584515039797688295161053959355589955644796620759055126807326630898770827856896237263959922849,895966529439603464328500769327413586676351204824431722161591179550130447691034634549656179122358012352674,135618089907402352421593808113302891134530586362427546208389384559368598834573110645773702733421648035,68632868867187703772721614698603579552200962791292486493182448070053785582998320117380192392165759140,8440641630895802628979166848249904530922681191773221133633046385554801396495885194937781680706900035829012645,566472684159230769927965346619741355890614909758118718284545775695464951518703651679577156101098162526010783130491046,1254325688354946505507730033595644092342169233304861204206080117740368282516331405282611134301385693894823,8440637149765946991603062521215841603594079359466149055009293537308501246111288015023196869705656683343943848,9321351819217830380669995677396407854680170100146881656227101166539375475478515263080801486662241238184138921,8440637147031816823805219207856748726441037600024034623387652168875855603809677300194032232001899671944206506,8440637147305223164403095637613390991953636202881802240568221603725161140026950428891038278922509063142807723,9101175951535637037496377816081772972831398162958373637130499138811930944108033282310163507602652177837627564,1110983392521440065566958624366085189074276541765899245473613460683240306761993671121687418155786482522285,63885000854885028706080072550007467487066916021804202958415441985946321631037913366405814610753732182128290732206,7339757812997020541800881218723093081332170029197205507516409906183565568438866203163681793960483887663323311,26286993318060046896767403043166384,45617381099067887196261946242630942803121271849299053627367603833717155882181345446901024838793475759276096458743088866433201,8458991859568465378858358211268116911020582772670678100235846687890393637271168985648944762603292288140548280,281815159004974887521045105129060309182,306421453807673960557852042707374184639,4437010450491282843585693620416,82522998042045618962953080046367864488509742551195015419116152351351973048006719444278769360965203003767637448897,9101164750077562348947780980149603347697233014522258316802904847269035439059361530219764704935760804795160770,30506011848043777960030401059264707,1644360053834293279819031520467931030296773,84326678745615922881972205123530837276966138679105392807537126605637517851547113495015479697305081174741658409159,15386804321590959016591831036283996198255175474410488823266077248860512284806665652920220566165719,212690516010925636151815924593944467672,30830530399284353119661683441015010,30830500683885788332508126117271780,15386804325570516309012480770094401827182420301950927417113438261445063413609844280061429736577259,1256612733028148506866252783896473286166424291173011488447501669287913660190630177569803921059026014345452,3169272794910591327533938546926,37405200377614086661654809696671983,37402575864938745829571732507465986,2700641055169211539279876315016958179711310,312081715910103856817697537024860035492304330812520642494519753618807570806603296427778323299468618833990435194186398595482229093,1110983392521440068053757057605457762579548651548020439281929481101290587479108142656934208705063977523652,30912610779272366369140161559665147,4650379954429028284813426986707154449124852513797387392405622500426907007572903655530809495518545062209370732354011765244,117292286481190465186239730601493258999074299943422,126047799707740352960688782338748198419506252205948146205976665290698786967011823348141009376372693503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2469063537935061132098442433865277605925918194773130119919778402261303309871627708685911800376907340034621816618630649186868234849214383801964118762461382862345172532753569096093124533838563243096959747468297306818572513633593986949764714481867761407017304487825536539243044261042433002867002451634297140557019246775901972147886944962003960516427921959272814480642135370435539154250304032574607543303035732626506035291140655107350711950676140992160204383435774977515315509643073865703709962233363682161684978190861452363509864856018339187862742800344508164843527757099471498504419413598277193994415348625886339102179939321068991109198866869835756544647999031587892433910460775927357171106095335942870115894904708202063125993825294049606873660318277127994583534876548270215202961931548794515862590992903397878797605376872760108928123005053276490972520197883635439966837304334546895023583485112857900787861513465684774905175496969292674302683965234648816834177978024156865715385310209762353615197626485458498028664753642029940685963621007818463247405623774611831553950285884308035115826725551693782128620897619983225001162714236986719138472081612281179928012039344092917250282109995707745864006409668452867784582997875468672436567652639756035457378255499808121084105073451030231658844109716972979150856768284432080169789408393788561380602145297325758929108343011263299679553924328483851763171936548926902742727803533444821981961329529221856060722124146968801492365953202654550015539148043070554095106579190306211847701161836010006728956844387644713188026769654169541927951848531286229282607759289984766248342044689894266199612488221193564371649830224078552157961728527802214395075706470595907626568890140038391887905146219637640764330153266548290195717721209856339024265943780484027280740728085273074411282025899981200248227384090661764876108944731614715052295255631053711555425476439263387503630945337217629788402664154274479838676205956837071380734652445277794959213169231996291790845842784418027523543803928818779885930923419346279609983627727169064940077651232184199425491491912302203523113225514593525059054951849665895215188952661411708983076953573917374833492444734666802986045183253240117776202031899406127833156753044421342841279372908046916999411881317435545224444320733220783377488963508142386374235312014429584585742668986805035112787964542822272169486298127045514617044201757417468951496414076818285998188445570448031206097442605635483994567398730567915770163231188734156739231953248698278111970912299132903733486089720306680849050702461169867566232411326015335518778393431009793532708591662106320221184571683320389950083728184935254773996635257813818660248483025550470393640214065928480510993437810260386076878554825009924523225798080793803562000069055132517316890691948517671981569481711039591328637546132421705566824522402891404225892175647225242888585002957929504066601396737341059645791495234451254608352622056908673409127054746655133091308726404123868093870872554880189464399370903432394969192019969632988095877909308771256)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3941850151993125098955074542274,110464539588396165534929327188489731014587460565364711153112456068329506074025250378731509027215022792,10294171508967427093019374654563118778198887688749790508836588807181766079335635448079262254536438817420516042,10294171508967427129686022228583868331030910080118597407763019893168618590786163536458125650276499528721668811,25962742118342052648240021454494427,3169280052597579674625787304669,20447105414891166189249900288088799,73348596419527750458089,156867321842132405853503949265734343403,20991059115024467975846839666937993247430204287036080617903183715497882125023167741974670931916513571318660999276355406371564,20991059115024467975873718244282170485215836873779572287456667476341771089351294930514191241835424902195173946830497459051245,20991059115024467975873718244482419269833422194004105572410062987085774638322231127696726392568758001487108998395150154701550,312791155594304672539899882184469240527590017315097265878665350595144674955736297112957362056917058813162285034478319,20991059115024467975858040031287174640359520098040126462463211468605132091577931203989979849470496874869442855942248904891120,2218307714052972617448524406974695562908411519331187931585998012119310511154644240187413339351959031492105325466751368537915797904113,20991079307321330934404747317531446773276773023868282460265809715668861786646173723209025744513448564672452963494060368173810,2539937398570936700435125599204065181733793511053195608703476783618876565459885228919229344572475070706247608506936513792404963302131,20991059126106582887113189617362457808716341527135098433051320738124850889980196736683557981058749491747750935622414718049012,20991059113793155282236390769265573253885255362782474791002514037665726760248665819989551186573173097098567927590486943046389,20991059115024467975873717970875829887339346327216793897753996807195592227699740377292865440591300002273183543891350331169526,2562387610756998405077064035071400949504154224024713018679832893190648101055732509425786971685635518885784815882601601783,44542429766708175118392358800038648,83575145139286819514812746010848826839793110898285351224668637833544342549808515860829676347312036367533830085370,16588297029297078036789238708715501317974163053318948606093608095495391238005380161889201166260988,40080557174451183692190109838809853,30587973412387928988779165713177344,82372783110446607218410654135994876656924847433436496671832612031834050632565377676071936347553149916645855894275,2373971310124390039708249346681830655826694,168219464888174680518550085329986982995248639494846839500147293134936837151980337198604519391424433312590719699898616996373940689802146978567,9908476261538868931818105209891721371405642154296488386125739187645087701618251738370391266658906494783494921,4697649649855430630437980384785907655542256703861003252305361107036190227126120364979769918351747118179064588,281815158995071367797147947480680504080,116206239724957099510864450883032157072395598183891671161693388789242943054817197967065255205023816468,2461073627982274156413220053290375308221211,36347989615260735199092076455140125,11330145295695090796410666288185233365271649054,103857689066296004630471642159455290829407697806589199626083104,30506001937269170889504483959413537,18290419860118550207882520534601810854313795880202782539989487422276287010506989175680317531134754,36347989616469513300632329734069028,289791500822561956476607513468725762853,3179183572912907672899575454508,26043871829302538359198280382487342,47371563053654512605999,212690516020836410021160769756261554992,135891329263989727337504289419835850144122564837176754702749919559636682654863225580983353797690301233,281815158995067740428888890052562918197,25962722379003040868005932969007926,164843095365997562055793276340720114488,115656872675160770563410820334525127482,1695174180195558190869485039789242494252240934207594539769433430544586495486987043067688082391840330220706142412350013234910655436453835342388027,1408686131614124152278423884332847449634280586466187743915017618738649889646997636701446674899545809997022615279504860496607488088892,2308629781919707270153823796044928323427133,11403624619292055418969203638936474211744046372067039702128464273393527405015064503282760254962262471129383718141996844102134993905294145,223313372617278554805225365529702697495476558825352292169192286740247245546843958886046533,835967140690066842693339587155652469989094301820772304196784429894,42269452840646544884311788559407948,1137860329494364051685703105993639247340371313422652422656651441930781129182024976031719786638354267544397,2373971310124419751478118015423057409514324,28559851264043388645290593989172053,5476950207681667727348360911702,44461359549411616743750903688960855,45110396656728470197317215730113368,135618089907402352057343390820978690337131478833017751212938102237092438599858283819729149257445055321,1110982025155952435174289670428418266949539309321433429166527712419874598791058960495114577458251715877722,34888131550802225155689387042216797,3723878398533656487157964774238,14317906064598445457302235729657074926240242527,315254081778509811820292593470102280438722457839879993400453894904225292590036993368810557028432432317109940081433441,425749463946942461525204626952041485892102209644524776645149308563778494578505847307319775586525355244917319834440389643888616481621746702656790899636411234,2024938602694827664838828250971006181017034249949923722656133706200876594227702720592412973924,85508105368150102447628187303475393256964313160549,5986529308893001942756713143163825739201733915760833820943425162191336173788133293791355136623555690143495284858051317106420956261882612572491750204455277140838,2562385144524194670354101893946330025218989581404447996972043749996492602083999267676001871120447066853069810322655779688,102317425452138002376975518778592140233540389444461,87787543406,618765963201317708668798026772657957079219382246330360826515626866,2983751331256535765979221067697200902019956,980554908393378670689491458935,249905167909731594173447424219434097528,30181453675467800454776167274781561,4605880581972160249107223656739914705012428329451580218189979515335651086948440946077581100709148381542128509,282480259840127418054408643319870987137,307071221468006483743758749000073157507,343615579006593158382684746884321713028,35374384431847737260811980162898821,154206026214182859140728755763786554247,30506011848043777960050192268565384,22554980417666104367175560438422409,26960931164773413913671621050810905182412361387062026459257339713196346077016813442272320942484603289212065551599102278597468208010045116138638940499858603288045260282060184465,20991059113793155282220712556070328624411353266818495681055662519185084213504365896282804643474911970480901785137585693236115,233962301564954213651421284744607832982,330332467688374718072334730655377562519,1408686131614124152278423664154734007759299040967890872042184502578803653860762647493615568120567953169530795231898289230839489338264,536913062948741954362681055408830244757113503539408826114999200905130388894525002703054322689787217437378873268149147,75533641056347204252364558808581252742337174189228854059244448,103856217867581424522463737713902342651320371877544287969549218,10691527065739337662724047892049519300285565471582461369251,774433763484816993064535980205294452790218393676287821331457194955459535814514803791431181973877558405136070800202711588290370434384908051913637,171958756270280441658137310548001424490898225981960815650221778285701372315111857868867727596101801477054306294016754264934816678,1644411893807714120905638920900926028061608,3836114778784994564571212357823830638083546025,309095714281007814508863939430509996571670733531035139856522917195325005696903503344923792942668077532937543628921791,16588297029295621012878941579475429656009442202206013793473523193732818562828888708421973434997696,16588297029295621012878941579569805925796211536954778570224515122009585979675854388044982278462401,82372746416715879092079915665150630293524808973276269106423441333270488472116268775154407519449627175130413964226,22717804271320576104158571121613763,289788985546274739647263435732494719941,309095864679479776728939814848195186460739878533670506799484605940362280967091562354363079350262845278738527103523783,3228691499240032483407235750858,348932491227475346269392866984326142924,289791501119667565757524818067067640782,50420795537760240583933042384109827473622100230594404563622863,4624255447016667808675142619073820532069234166606368511266171077661310145775065633397415155804584726187776976,81921771140855517656613373013589794209501567818674485532215085862639727537577379682752062417378702215791462095825,9101164752265113467279572047777253620860569469560905716835417990077811360938265339757741499211260856825060306,40242806535669791162333526314458072,329669314647975300667681436734557002714,3118053414521664045118381688080764534955953131791718724941753026361750368349411690797332727229703348410744016878214431762407180080079151043001472853838689709145505764341038906933236061084507250347251265216207611692471917567]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2110329378138725591893474872601813367516041827880089145613664049696174045844374067791257593323867354772135116741767308138875169722192375007802156931293703723106565675387163352008566254171235615261730452139740850722815213339188518705905537265926119638245036111585904581865239508509858716000086742259884773968251009652218433243929461522456111363118303075892011515722474850111112711498032629336860110878643692114033977000645100521542480059663269270221727552390492261753987351663872540300008888680254789701557457869047937651507312017156130384684335211195649585814356989437353476959563071634561715370291872922344829205417104417490595789403742144747446828662262577900110622308699150358699619444667685096680271620209841062133120599789780113436770135689638115673291395982951731494572122203407872376204550071723027482056544491957391196301021487149262276178767075055639567022791787627133543026754651254998745159533354308637319771025485090069979507437938814477582534918309048067546091301936868485337960046699564808196862101387530692975003340235911805005371111571966690079080986714329683748307127548783577470066434554534688216307025186475193327979874860380747460699401300132001868454719988738653894385738301137111292190063723747423411902118402225096062100951274783852139075457826700145019951211860857584043765554080749922847126097325297015679062457799658107399313829228678943166607591171338700345701694621413200723552613397559840149545022844066118814409068939989470617251043621838238635448797601814955429338530002042380674394569932481050200821166347372425798535805096982176718835676675111661405864029226855716595645887755963011094122664049202796091977460760971587773646824640957339622374079880349661328531739956800761008406960351993148953072038894661710849977240261624175763437550536506730097326114342275351789521957116435081180426047973742658982577159585666787629293534422941059298422302665173180610607013398195327993161560456779779872606060155337900152540873072339486958008152898914388291682156666330321976485299529955075979464970935697099422353969365968542729645481713046350652644011656777325115791217447003263574043709638354970798438478316376858468410661618309074039981462995261543704592267906881670299505069349786940507660396517361505769677149080321376074191473300668894570317216356303075719540532816869134863453931793197116513848673467295999789199048117462807746537830556414827083997661243750658091420689541468752463137930138953435801192450116783301841674065539663750077838399118874151544282743389545777183714988630182690681601597861561233996017084906828141157821123948804700519528284881281759399776804673196201236302417182843807855707674913437726879153769860513563265479054567574133100503224302420575517822184339829083172269378399114000132255392191359109270934700666832259819040690640674750890181900752943308743090358468410565930650188151734778637797552251512088060312115087241190947190186379267955199335332241151026262579158823565834481702938448767451107732039198820155954306534299765633216344044630157136494895679511554183203093192403511031690491904321799187881756527983658459873624521652214814783060989046709760562315326033768816148963672616498711164323638624892046512652576309265132161491902404534438991437804308599395150483941872836031310984552647117961425531345863739154699504689026842736204201422896776678965426239357233736849384479311324655374234685364)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30506011840789780032247877854731335,312791155337426097103823639703425329621864166467703052136407903576660553879861318221487802690122648277434309338569888,212686783750385253642010752775200611491,289791906777763158809924318839562706085,5538024652475905724783647090723664490941350117159697155200100083555431291437702233212223081728151095074535400265952828583,36348613611995264138558119378984105,1532004246760034639519830556694824238027497388594210394279706669752573219849896371307820457138,2562385145877010250961147246616475889308573837131295445231364884462600725731773206443233483665326219384508478696372411571,16950308711590272831140363584301844052973493429,2177945404801116462586411520497713007828151,3723877189607836898926196858041,2232716272766612459647280566053448789939712208529130989330400829122423589999035899820152495292,27423036036831769076487460338375870,25513157709174282682218376104739414928141933905928956340706500,30506011840789780536624645155888326,26611719850481367339888204340010184,7405826668990339655455143555888901741899178205972399234256,233962301555048275485426931488470637778,37731428787162574456198498360538999630553284497641659841103511848756265870232693253079601188177726075416043363539,27586176753566502289896292148354262,2341300876746955265890076960502016124558552,37881900628680596800355847173487625983921856231820828651614549219689175335111177999965901925942915207718970596569,140265830713555751186249293874071092874828903698963179575601460772456588653261977427430380151736409306,2562385146628709016069453417083319032190776978036712765399881923756336095809090506191868613186172048177805758424747711708,25962742157029449979516414812232925,6344161390467620807184679080621971260729127333176245460421778541709253328416115929302268636953603359926540158636891311168348670795862203048694750432,4624255451664775872053669096530562580238729079315396195060237417813234658001456553417121292190898858070908129,85175122133508940499292995526119079468504206339053162094402789,34400779244806634040559831465860327,304683695435537670540369204,304684876171286770165947716,4624255447836986812249165901489245997423405687299040423147167991110996769284748367029283225673742822703996237,281811183622982011441178835392545430862,110464539588400643204674809404886334246917764696524895405027664587770772812736604630374999983620136271,12163081962518817783158759987986129997195563074266295967058,289786876145964189709578563828674338133,11449101955737750210540516575704708273457645322642947511752094574118788041590154913013940820387244445173072665696690671016124425358318950,20825795111744639910851074850999153988345452499451019200786397658880024329087813945467461480740867474262644785478030296456640,3744139305012580874160590059269187376233847410749364690353125339439407509193441025237031252997109751428848789504853346517050791055728620110468436010194412280455319192182271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2078349410084232621641934350101496763485258599100561209018243577853644659714762740254937374671654964404360877759664666314584197112751171250287175610869852953005715206288767663719308857272933170889485550969002288815572028568399287528522359035917206617269340547051591893386545594682059148232221298117079298726768478560986076088822483015920951875790844367289339457352361962056015992535468634502724860484365066306937002696697081207661412886150986935223848477549076282646944972430521221312323884374960359973738744973250036898642432817617720597368137593366541722276746915938524587995536396209146623358149738843692557975690891678434470418041036459216374461499358181657147749526994938998501342092975302846105876345611249730728319882205367668920325755041024836597922555266079935587316151247132874509871724990725499383166948074604344577913384541819464202344427450895084349964752566812527777158868186629920650325601165096793250951123701711126989254090811336296807648772159230989768652684892973016088594679584068667187616945905427792544069121906496757766833609318517762970437161297945997635486441014748994828537751665816492784848922221106337485572082526247576311152906271115297557400930075872276165753784570074004777987817421940031626496741517673185100501612244660807065574375391124475724437317177473356857007361203833260011836362962045997005239479943407509394685914432009958854994650600042746924140487209518987855631871964777736075299233403896071574533711659083986925882838542456239966804559839181882236971616900248605115422566162580290140799385625254367295413340712173564257156051816389308245090725690212876213012531936927797599102608943534089919945906265445003673367614233380473620331083600443121521565072997083876946986420101974119753068574795912204425037935369529624646020958789581393799072159323056793842986431032770359108768953194941798809828659324959941048867251216034524375814104472702101164616114305859098409842274005671506749203168678984209134133469899167321951705186428151541278640824403748393674771035568484680034464678786646155653679355800401771158497721907470849978966982660844311250438064887597297284850858683482834522109487543795548762384852587277940183276192838350806954122843521580158002380553223837267802168130018730512264988056837361265793923832674325864404515344691583758094318552272180306180953810284280864424307289481551243791325665582070654226781560939167261723418436639735322591304061522178531105978762296373751096943719404718715841477801616850520898560840967433156641363445901838819282065355388574410617717240636992750045106449751810680211585744765249521691477662793909030497257594550300301274189761166794154029758028352407548108105103869853195700731118830530318616050719437670153932219599149077180845960135518002490497175909185382625210697812190933300772619926927714937433111383304771935085736936092561082401587786094016036734316306236065786014110834769534186961335660350268296760740341492535093895140)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30994037522091017821628415673835204,6810549741266999499170308890389974628154992785249593603574492613372632925268332373385570707036155083842261510432195583609770869608967692420009690705221617032906,233962301564954213651421275933482196683,5877887139399834095167569058277644270212371261613808637725921553686243,312791306084523298633471322018444253371177015367495254076458296550629100129555088222149389217085003514751993595928505,312791306084509859343430825961954934481031322998709836665986221220645755813821451864383329724340448621080692016652286,1110982025422987483798775884725768415715652970546402290596971633761703923090247328765213978774442051674111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 266278843409757222936208281418882067488038740262926563610832400004631846093365589526017332451061717247993056484241478622620225881662192003395535105304101795721515469173354666526627888784886037394454936922798503657499556748790346795408161053516052506805771445475111798401983895293810362111706687984563008655762299026107155047070759425169749259358068627708395776912813949097250323252255091455949355233966230457438995757664762948420968679513604301827919185381949112457001863083166374105100384682246305522227956004427635331483477701776416065018088181009519222181698266657459003824673652496982924346521019575343258929644435923426144468216392331689216388161763277543138064479494052221012191406334191049507293471231590941700170504077017318535844104514181048365455424673372776057443257256150806842738490455758153723894993462154105231629025983048651402307124987056610189473769477357141799908225493495769752903826375981873776028425626407694113022394249189981927652361190766257249412057794388430010402737559080092323235058935776262613108522321633117332019773506610135489677719530364884358258597072062272168993833225289235507368516332987345907545462900324186649485876041659334769917660137408988737902311233371381435460900864472275232030777391866541274987634950702920008441193685261970264046439378950354322812321497488933970469734949982063804654124569652831454957324446679915391467629562226220476682049202047716868227359745361869829244749687422425228930575962821675308450634309611096464325122298772913828368197003130076112997608371997548585820696608610057981597318309968589889148188902794021683868696148739717452078707051377848923516592119373408982486967249379281490662681550537041324829202663182861920643483123340808934322171729153462214052990890650088295214718540760715426038623094505761121790565623064725124050632196573869443688846399865591168025904534713436064411901345666924034152602761543226877734742942171666269938243710934084985955904458764553143372204333422045983580165764091077839517194695897388605918808936075350533840273657919413465476332287082420747090569859181028289252946766383402550917560667951110943274089789365329636377799741203291648223801255288842876775151544955034181519281399594165302331760120207241591594809442200365779608893794317034707430164224281752744580348377810620060230340880330486321559741390189051968697435984641562663970526378105068918505958430676972164632287903924678415892097870358332552136036323838708232643116868471249591584055315285704286860907921620871690668186879136276802715572712233707115161081117572526827498646530041971298109243191491312593684244626691966794203057389745440838380747038914735658245521886317878874222889226012035165085719314102076152274446660528268336083068325075212698245781978584038753410228866783395731204)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38182532481019269939383645747308951963016518920740946858640869201950209963924926318535533984783086003266431066118,40891804031323239267119471429132295,21624860734603832013989061646740960913635198615203051957171112846406240642225960448308452057452666859140858600326684775522459154720595977,281816538654496022417107622021683224586,281816538773337057115110561200664223755,116206072740949584000537286114451903019057662815198176404759601456364636873007885617231348889903702036,2373971972710176683570887388938277423292437,329668746621658106478640128922217881624,3248500954916242623680628400154,289791501119667565757524826864502841371,2592649582828779881006801838577472042843921114556049051483778711104034346037981991338533787320938004208350219239606558748,353595011656118440685056017081438380061,3367464108536527704703445377060,34401432941222511394496344577286184,74556741650555809724239706973552458464243035078581204229222323427167829834078063249788313498730013581828525170729,9101164750077662493711942538084517813428027452528681671717338157137030331985502799406924764134229695827583018,312791155337426099838387708386443503690637211946916274650558048348759115710889748929801279932513155294246613530288174,41979616403328617031126449122228122438261277545874919123412224320335776991863345329127188354642694073523669069453806719311919,312791155594327070807907727379662616998562581837199411392513019983139414873627505967614943538529146150718031056183344,25962752060549764136460023461879857,2923872924840597328651607569360796778831922,2592649582828926664918225203154215135381220448120260031643085481095953551723702754402603450348654485395749267283546054709,289791906470754029510015992413751484471,343897182870323434220625242545475628786480183076899840211546761751731577386743271141627919335981852098739236215942660859808030776,281811183622982011441178769421579329593,38182514101673915628322293912937597618362772654517996551106785812639647455048831414134816189302376216458439008314,2562385147831327950350006079982947882309901857281577734380402323845705850366134632815041977480980083911679245442999230523,8238815992433418513743719405319116564704112533710523112357034505465860174982063662227779589643871213655793761,312791155337426107494566240265455580275293139998404635429627070670886387989817011967570109527496626782801343893577826,3763488853013401896058120708195,199441857269608795981767017618655297170654663587079601732050015849375589690242356860461158,24345929842481542478243044142902266934502686537645009960680628233734027779709885784167,562241281979023467908596637785634119264212442560007350850711177512545418768889459750939473528476494766184,37484279964356112486494038563168361,25962742157029449907472015451136106,3248500958310695756813893378155,45191318283739038639238790670098540,2069129481395296976457563914099343244435565,4605887303120431452172668256901733353339023975007982184366965708598695742605830030290432505225476181838307438,1236408277864387536907086965294307052875946434946098316422198154335102063673036566001920270676124265914481,4416015825037921780944661925077989312310648946,181244044937473800445988390233830422494896011616371,12677760970163748110652309704244770722722909933247838625908,265862475864986437616253342092771205238,281816538773349146078086672142931599479,397747368002151592428150905,84176372058397339682805705941507680146060553493581143011422122634173947437955823011012984077874184124769468457082,37159741609703309695206128017842300,2592649582828926696275472847283988236847873224502287959234935391602635011490895274971372168133287161697009407899690180733,690804152229005835909408830560112079468047435424958193496293820535556808547769085611203967802154395011457825494278270,1256584572175066932551708814156059162851512590408851975493625110224260274979953706357287599402960195952771,233962301564954217783582029248094806153,81323278143769550160953639716452478482624330927460809506398549122853893853149747578503691870641720323881363316890,30506011840787271275027462660726945,721436679079414528412521768036006981406662039132610725,26043871829302539998677888865181888,395289557171661395244793236025147318484809356513270438819566469532362269344641404189249498161807586066460097810374972,26287161677905389708484789324063037,153391671408093204722051378777587946453588618629788004791365994292001723432732295702772003661171958094,329674588074472250102009677403098456399,13384316479394663032653878097460148340865669054428502971264319513547138533284887410670825038979410,1707381164732808207304453654812349827792762579669448590492827696991920836450869561984055874188576932698427991284513769374069195751191582609777049,217312732224351056501334346887099588912960089337311453722473847769239291221465508253002223594139547348922664465205750777587540456,14318445094467688901401159091677873658359521773,5753820489971851620132003757880883223624238315950105919923215069460095626777758339176350568197209610316611770179267776153617448914447127371938511929395727926406004083717237726447086908925419083247323289741271551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 181209717540846018451746629597668804596730049859399242038595081220024926505036290813380106974849542485616476890891341645971132199685832476711685860728699295601488311382343218812559858826834055021221537482921243420519632368471963940979924499832346747663812121807497594747589408465129856052148740629279288145809890480244079350409823766501020193231149814601242141351849110808213691166847252915702893350732664888348078580382183660697968285184517427585559143325030740370870125701708197367189804212460188233407394230894269714602142936730703687746821826585789894365932795048042761619460119062458541549086310473520893938044547386390458061214607767235353454993389586747881458300428138328192875505886827972399211417912248856757772493239126012836782763651827025688586223864685239170040868296613710710787404697721735121618733348318167630888168240225218741557875864086712454845922805780259120160498852667847769280607059479888735464374805910381196692900958274738433424104344064147533156521821319897254380997925824878190445607476408239418736283205641416287793823771089964819722632141274592504254361078669897603122014866095299633297850338868541151705515004831115207264600840937367740827892885107174030126062142430061736062040061665436941526377476733387737673764455509831902991187836679682325455569222317916979986731238646041192215075378845725386571220237289049218293110930639615425163124318115829280607168480250625128159353289538471781419216623136631624472131151526705617831531229598232921582315180999265250465961758318714714681326788989476654619345837622969158645769349910668411084388178575570325696713057502854263495837016734006410595146161944421984814014866123075176088129157410951607653711035048362513476088467322664153314473584992593327570986475742733094956204436383094771053660301129933817327408226572177921964178450658249135160947512563757641459336942494334964313686715460424146628657108456603692310604912871664833019926281215158726108081781637439433831351681673927092560929389196771590391732122607797432048152298460443387544230716352831505446499623951195003754908146595947974084207725456194366315686223993105077160249374170127113601976348758873797253858902315182486245385025903686464316481858699539990207531830723883976997402882028038780959223625856400099808935130118686818727661547967842375249907501116326656699547551840577134216684101139667963552583018524282973086828794128369203192028027687696111452104590390183375553128498375568023125098990996087737579285439207694484885965443699171246174965103927057667776374247220605192887623471212861619004572388391892617643995030874756892443863587784696015877522131672930176870929732762360297189123303647339086244750795436404357376096295541778729554726781718534521794595782401342131727849847014000662394847586935062667631369593735624357961018386413177792422192546703144985772553608213744104572315246249791920365163180192004566423112145574136814654258103892641467254823605699622502767529526462993321243274311058106063559812289152399313766654710566700680889763343371579290149561412360030144836820687928641438818313069839703963340270263254925052172967932)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3061199301065730597963746537144081806633935471429079353686970821161631232429046405614246076624826288739070192543620012003632923910775,312791155594304672540133428354182514055918873368674585922738330856529143242597532353094366730775607264908377208234618,171958756179494520783724739080344020137597236919912273395636243364058447381281693834184072945180721131822860538149221008830210695,173312846941654870925894993532756250021923019998698481653381100500616575211882289625622132328605498239629446092498658396578357896,20991079307323435283614074077713511738422549746251536307238729550503881814158654034397997182164223712085828915672501616485001,173312846961858250054585233017154665515746171324621023708703987481585557074483025175723498330457298054836173030598699718698705546,21156353386432479361071165655782849962955516213795075840536490786306407587688685467264140857040174744001478266406114498290315,2582562669242246015755757593086199732926445109711344876055227302048150632056972059635736189817676260443945922401382015628,2582562669242246015755757526336601876458586576147063625963234839788593705674668214704381302589448470841946658983563600525,35038528731028451527801274988871490240705647129713194553753778450761344883579319729560285708227487821696357868946659387482766,21156353388898712164866361452189259408985706055920863992449630485549615752859643598634860019443522192125404244695877662384783,2582562669242246015755757359454466551232148444690919048713338373808097022986506817589211129681114869030350341614916969104,21156353386432479361071165382376509365576348903642084092989202365307049566137587064840162773236513820972647360479500745941649,2562385144524194609876345513474937624488520954521413752659793505586542325956618092224536043466510916913979924047697388178,2582562669242246015755757359454465556342775317346017909955345364926111954508980884501091399631797803925604722934842237587,21156353386435786164141111450902148739950287411240909958453634804030947899565698189215847906568305247649698546746590530478740,2562387610757402067555719516637301710491024855801896583556076525362194372611677265025417227371326681498508217605859418774,2582562669543299824812788263202617659770517063945367205595366060917850110615042142126980234909930815550315142343093756567,2562387610757255283644296152060558617953725522237685603396769755370275166925956501961347564343610200311109169561919922840,20991059103942202244100303485633258024133007684473124818788987365426429831588999744175385247925542021459519728759545134162585,2562385144524194609875798700769297439791413995929412999057542675296201402123520414565299869824458497336014005279240856218,21156353386435786164141111450968918709161165087454910208471375386568459651376929454017981057740954973038617173402136933933723,11289017191333426169787024855152584715163678124663966848984002019026197570630205617269251037609091468480226544202769811013867338942327396133326922512,5890273409659585285854238808529779537328429984802203241649743533933651149867455218764080591259102510623859636,265864991200709287720865756672201040822,44461527909256959555468289969857463,281815159004974888111431009471082800069,522126037712497144959319887215651866780871187058283369984117313029321088628002079879820611960271116848456905899418577,10981331072438316637988319656664185397539677810767828025844612971784186971472215007861689484616665,8217216617822580619037305142573120256997975540140329450164686931319640780536973905914067283052219260153822610494256561793744013599903206037612766191,42294307131315671049873665320803924517058675896080065145585526778558341841105434096099955144754047554874135992436696722022553573365879049326777099821940807521379327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2006166647824839558476877590871649171011958048793524746962405154161268412105165206846673175791597737057563056813787995094176556262189729603755380712158796174151109859580878238962592535040034190031251152083911120692517521990428543235818959571216266692906020461088926049586581453065181004155820575256439942566058013644663984860312091145444356483217642103164947459803408448379770872811144420787384191620034881957426686928951049116833207668930238223303171152553908467641676641031883488890967959796213735358807849027471711709374324510517614965468189291364310973273164523570582882186356165789551997773618104938471901017116203043710625687583690669530349862431042729324918964525863163683064509945782660525357627234880890201117992855728247018057825909666095619776592798765125961290072225599498559624311247289906508346494937456361027200111054950665026471304588678264896918041900073586504329968189878338620738570473070332268302692080243727184904077991731488282124594838773096996940910327142286082502000844591433568176871550906685721352924113847287333194424564244086086747577676036905933349101206307558001414812253380141893174251858772459084998168359899732766868838885127652176240096079407018353064046513880156945338978327741610816665215688152300170954808037903592194193549885588831466220895273497741503094862596390948492516298202325434280241438960210557307479252757143214135421103567681366647086052818680276436445240297742669784376467887279904250882056164929225946225427841760890225645983759149605680798863798596849521849343859629918414360757075905406054224397246268921681520171986248584708953897974000995467218548661679971107301661001105743323031891088200132492430449313828307225618263938014532800238843887835846606668275232908434730903775952098564488731684350711019992225092286946673252824392380496646720720018967541988446451765055081761040372861413645228621442684365559663839015599145269359524531593390241242159265720836561165580744063167139678923834430659344977136329013322415532383576729206552606157170764697077456048530153217967250088193929351038560708915213974073250415801182009558968591685181958239316945505197790458697128537281346240788085216243919482312491672501767600427456679450197368760649971224222367297681165740326180189376219325097088964215927674033873942036239925690404040324152729131757081768363930739292993194973948341771236674640266315204220340838736828850991643099233916503413565250108734235000428181648565837837099258853424257100643421443697592012741534724194549772583015072722779197747615936239744332087583838484200421785957047556607392489790747308620743135981626766105659403303499720029537165442737159261085657406856972273382730059042582743724297904048176355628276314081339991280316179233575869952266527293264943676589503802070518814619032834608674115907774078714621112092623983203133451344627278210065441339157499138113835594575791515096160809345600537618109890593292)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [186104252313359596696378314380592456725,94535326036262944450975428019511288017309527450777273758854413433742839430645597178226943355145185908564509350691813998624618837318576481339,335773961831563606185106332380087006211243899484005220535030776281456398985217212341723101588513903214050192657524836089070724156,13364630300459275581077350427249839229243026060363548599358,43567457716127400073773138435023935,2562385147830997679821593686560734555761035026461339358126640768960929246065710659045208804858587669721639526321948304452,329669314608361218967845431165408781384,10000216203717714557692062135447972925964546852865537686605529536060869200540114936780814873689949127727424619,291097155236839750183870429607280342446149891579019909379573220504033291173864287474897354292736799531274468084833942778654336255,281811183622982011441178789212788630784,312791155337426098744562089062176050846217220029369442825716685147308386637076908029529649816008059577578547589522689,2562385147229770778636960507065579618254569045486308732759135104791394377060964668016356175227529079616465788934731965698,7798791260895582553357194307359428758714265586470390965099605648869432269092006402517201798202878801866138884,171958756179494519280345527730236184562094519726944232193124728521793727643734102272945798560732406380730727967030118207493088522,21156323092444924490935943224563185841240497470309485932849242848101879475575638423861188329933840886835082003011528125359371,2562385144524194587474249716553631194861151571068259724720025901984168282481687959593364491531978364202254546491515446541,116206072753179757030326759218337063277003817152474698229174974527869693754270191404069742949974943067,171958756179494519280345527730236184562094519726944232192130701804908126072152524939636369137344163191730092495977702023822943580,20991059103942202060589053678007346748302553677605497093765954810169448983417056267045455216636409150600310450957893721236829,5070913132336810586925625681246,2592649582828853272962514455360171804510731829160150990742482234783222479916429224701272041055926273832290378307489342815,4952060006904763897976054523232,2562385147229807481337058044489754664457232911144981041541258896960800950282447596257562889898840177950380361378944886114,2562385147230064353182048932499055076397506744882350256820045744446659560232458931619684800197344020028328695455839004003,2562385144524194587474249716553631194861151571068259724728253826922154097570810702045794638663925881090106453519337891172,2562385144524194587474249716553631194861151571068259724728253826922154097570810702045794476404649051876743061941327603045,312791155337426107494766489050073165595517673283358030940371074219857324186999547118303442626788561834365996589229414,312791155337426107493564955599658105537975016987700765897541489716672018179425288069012131606184666181086871292061031,20991059121181031443999875950975882328761651600267952992070003135561581925621902240442854604026635554839102486357816358577512,38182514079275647820648470996570434937232089970793275186887414699862599129320883358847590892909849495757071164777,312791155631000650394873204224558929119517331354175950440539946330649732870519023233064303379462730198747859629745514,312791155484216738972576620999426846861381277996280567191071306672622373534729479967312385525871863074711296733717867,38182514115112384081389119176282251301773438323247869534514683022039582060831582641215781861587641176088081704300,20991059103942202060589053678007346748302553670191183664973855350146286367300081271159149681800912034744008090462698774570349,173312846941654870925894986812428364722801450218635952889767545776595551182812772552452848106545108970864133736304266958451352942,343897017576061876259868907348628663260180066329281415492226727032635417174175072452830158845521337655608475886191691449216640367,2562385144524194587474249716553631194861151571068259846061177865558578875935952279596062707849376438325556396065663591793,20991059103942202060589053678007346748302553670191184658933169074655878151667321074450941050404106535558140739052347674699122,2417939932029691446389138804395775427853133784754539597928837317655717079093313290180977468346887339435301975393408308405924324812147,44045416305794837099758831647399924159762323154066304494564446011059270009401725103453923517744032662808206058231929199764852,42723304368214339901855001031334382080105513788137742055995148420510458426929102411803545096864602093113023634181882483156341,171958756179494519280345527730236184562094519666206176583244980628567230374986454367620219829561704696548220221494928874491979126,21156353386432479361071164562124072030309034386336201536374658402403359522972088640349779788860006332317748566606440000759159,38182514079275646752654953036115393739721236886017217885535153521536214155800079447737728002589574484276027696504,20991059103942202060589053678007346748302553677605497093765954810169448983417056267045453886678246619952977411888732394595705,2562385144524194587474249716553631194861151571068259846061177865558578875935952279596062139932004015764501483343434589562,38182514115112384081389119176282251301773438323247869534514683022039582060831582641215781861587641176088081704315,5376637732640971325654154253832998554658486713142859435371636475959383546069546521417715273162113362159204841093570078076,20991059103942202721195056539499687854558741836652438589910716167077516543383192980388837368876627944463302240567110209217917,171958756179494519280345527730236184562094519666206182916729126726515400325162053480662888921738891859696987677286003763396584830,774433390253065493408986428532300734057693622542988072524643720697448874880082786326624835579478770808002431349079360130000126374041100165948800,335773961831563607087038430833487296564247537007994568684492814757460791147501478536485688251762604435314996768479929249663395201,20991059103942202060589053678007346748302553670191184658933169074655878151667321074450947032579124674996422259750430977402242,2562385144524194654675888698701700551316819507773575891938806019653872659766272786874154227676583546291532609393927497091,20991059103942202060589053678007346748302553677605497093765954810169448983417056267045449234461391011162028930259810418533764,2562385144524194587474249716553631194861151571068480728904221830750416582790560231430171492455076654809167294788414842245,20991059103942202060589053678007346748302553670191184658933169074655878151667321074450943044164970574517343413067149090071942,2582562669242246015755757359421870990882065218697461639216520358786942948005256063956417610031903613783824239462447162759,40988032450143244389577143393230502332311378214818413281488861736440667204656146167888157201903444597086912384878304760538504,5336290078295863378940780516770451494122085060129902817983657423513435926975533377751627064517111208543018854031495898505,2562385146628543877441391073881320490204894468444989893085580995158796268641219638186529281805173782548637950369597597066,2356941198758872125164690308737006928509638537580637773530061714221698992200632811699842875248445112322817811423352332270241350526347,38182514097194426143966685491822713057225884098274705556637486742839669253121247671774494298540621229915224778124,205433698443596463572145013833794328131027344713340661330492619920682787295727855273569877895173550681578037797994138790147230972527085987213,2562385144524194587474249716553631194861151571068259846061177865558578875935952279596062139912190928588339897942931514766,2562385144524194587474249716553631194861151571068259846061177865558578875935952279596061653134360441686155530347732903311,2562385144524194587474249716553631194861151571068259724720025901984168282481687959591370730667939404999580531690100073872,2562385144524194587474249716553631194861151571068480728904221830750416582790560231430170762258614316596493212226504730001,2562385144524194587474249716553631194861151571973327281953851905538262815358527376348321601983147992377974354375528785298,20991059103942202060589053678007346748302553670192994131304726389470987056813723680195967563353590338274920285697693116900755,851447774896482494283621399065400516268079784761191513373410498865408105657447144560852050554581132028825825147198352997722606152007023995596487557185119636,95279745227655845215596136188863060357284378969005338395335981314274377533867103832234333699355176732713058372442155655223080113697103914389,25440764036478351065185071602934223155504479616058807483991216268438083717307740073307414077379694065918049594653287434299435922306999702,41979636580850028279462383285567227452189851037748588030321568044506286218073483215482871767663848139789307114879034658497943,11539956782058857283130085893456648797656500675424755700262737287238704166001460127937385482626321359855524071611553341808477942663194008,82372746414475313897220066636899442905191997943721104586033221165627791156945036773336458989780948001492269049241,2562385144524194587474249716553631194861151571068259724720025901984168282481687959593364978329621938280600499487217132954,11539956782058857283130085893456648797656500675424755700284972083685152778091634967998831336192159620088815780286353058527961250827183515,335774127125828858985875678014674891755893466673413870100166393392650117442512960774863153914303970061687697619556086378393609628,355404679880741588998610258652095718358498660115267776481558402706098698123670355805887677660162505749376096042692144702901298589,1408686130622419101944590563166094823932678305105560998569942881309222751231889034179545197682919238726294077149722846657688608286110,2562385144524194587474249716553631194861151571068259846061178669076691749668360923946597136041523499537640212465222526367,31402720902681332644803451381273178023044083592374426396749736809517364803826324599460953120711090814131774734142526017611168,2562385144524194587474249716553631194861151571068259724720025901984168282481687959596022947523548195948062160612076135841,43962784309696056024889842233895827779783772568695769563158049108181410917057471996630557282753823586259645112933663283193250,2562385144524194587474249716553631194861151571973327281953851905538262815358527376348321439753587769917149783258382312867,3803079213181761403832578508393663193738822245637551357240453430567426401403033918440275136007029371127951345672677074340,2308641085631177171886985717294269946144165,285799435537612702230394084892914165162,199441857454920471052647858634102924849475887362724103736088720129858497376719405916661165,33137992820757839566342193471886125333633666837873054166580892810516426923186625569442036360229170869241795970661925506885119]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14458872541876055658829733699877885017074055461595894383429019490466640614327089516127456081049212950596164382444485722947732493741777762959612707892143658968154386815136506172958857922646278598342593028657819388042281273355558771368920494350407870290984725551850734916836945889569533001666018776735692487244032915794171297701581608835374921672688011209576202127620281886977705414489780095244071910462031495060286007953860794017822246497565383408039041355453697888087858517170703648077718618118159425223220098881371100460031150130429118644642962330751559361051352810546767290191758809027584079327619716658778071966481545838390120065028609757070902568480456034362120409022239604999636732399477334262800925013370808268172185789649072103068015267864951698592854730318027653549439058931203064144106511045220096425289858169723330425342810665138924845647010049557461753017392242769014061099945582795931057470837589939805132185743195152252501770150984529083022725079655699810217674657769423815975752195650248899078317895099164644903091257151218798490410389468885577903017190340119418448912500458014240099094341875944395369071938447977303929045880720379275537418086194203244704507698813309016213833949893429420800971158095543870616291855207888065268691470664514959568878372262394259791640566468105200601288489651561663241469797444373581844679356288739797374903698184372320237357916849641727550331666265676185347755453071299883830463748917233616401951718574656944248233372159602424120152654190808605242572005178845183413120999635580799293608347593487325949333954294218956193864311008221603502813917980207394552057234444869049232475076649546816351987426934002063007038746056929870262215763391490269520510861880822385733928573145751947438619510719910433896065613674774137121318912356437707533359687997113585659188530143978592057772932557299629089976668270423362614608132687346751178850625430183199868456605456240604108819182678272516288646499090890138442902183174284589789521443595869152710779062006177021806595892463278890024661598478136548570798369970488744797706602395690756919893738957519873250702708026678176037520842599691120473911996145356584835470102491002728319086740136505907429829527575589147153571383540088976527731606246496007847346429601097297655216782322471739190407783196427473296902083897069812648958675298425735539362646354107355567666083689576628825395538658022423805698631004451042245496694639333154719844496414424796559848356560328866658562369213150398180233231945459282457967780163395025443496826294481519139153141064625674433236002544016556460682798883771120789804624121519194691523265785313189185079441544198630932600074453731288514728837996224578064564965542398135817434501967327507067570009749519100698226866494759966226922218208507726109327995611876444706434011043402455187980724177724749827208073038277932745673891127413072149107530001743005451730893176394413475490851596393798398430845980663646509110717109647849520317962687495918983655797718314727397819744749641347481855129870772608875581991228157274348425833184174664936184851268029249819052190080101331908599881536370890105582084399448018214686153114747581101486552881823294221740313171197152467555510708522820331165396721182052047819639900)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [21156353386432479361071164562124072030308730822083376206717345474582164045980093909122658659935471763282022718122784146433671,21156353386435786164141111450868773943011346427613274386450117800387101481504331640482773098886547041327535535165015123404424,10000216203717714557692062621144843281363945281863192438524203216254815522836547403352664178570366096360908425,2562385144524194587474249716553631194861151571973327281953851905538262815358527376348321439743684249602866741059189319308,171958756179494519280345527730236184562094519666221007922654291865660724397836447054855936858927357721971386584960907695355963023,2308629782568754283409138409910422914475674,312791155337426097103790248602738182966449166390168423427737536863301792295127924754805967679381206364658865702807196,171958756179494523038197155740783631714263023990025867621102646577903417766241567276290743755953317656895705586679158463170455370,20991059103942202519311175417536069265736097145934728015759993546469784062865367323648429866469510084965547772820506150020939,171958756179494523038197155740783631714263023990025869430795752677163567341934032412225033592253699031748423442734310137136260941,171958756179494523038197155740783631714263023990025869430795820083613057186598599687018190775536000829972575642078697741149644622,171958756179494519280400580659826870797090946986421134854384163540327168647126626315828595464987113778389892162614246819760285519,2562385146628543877438656676711066598633860636844246849758508551902386479548753471070720093536156967577073271711184562000,171958756320729785793059660228600159261859030534671449614347627613464910143741755433814468647369014192356697628511074736471648081,2562385144524194643470602467960945955290050921133616434605940006185494640242533985776617212444049679930358177269637293906,171958756179494523038637523153813866906173921116013857091313597237056470310228310119268156547858910228083335481599070936926103379,2562385144524194641230857792549037381284416545004636185735306911005356293271989657843947175987648579032338822633365808980,160032353497710318263364307843216942699826778700253044043464064373551211920521433233947198525266696474360078788551371347535513901052167563093,20991059103942202519364932025545278401947012127193586902297333491632258331700034834266405852107915870059977229137131207763798,171958756179494523038637545553448539409001028089931892175153237000964992752603489337689162444641270950650265793085665643019216727,171958756320715009589503853393453323143928639367854121853396975110881753031248473696781572331235772091396131944549262976312518488,312791155337426102025438143642128476731928095355747751213970540174879107558405264990622001508951711888383822442637145,20991059103942202519364932025545278404433810486330545381978131645563661762593897903559777066373327386148976683896927259043674,2750660295324169061868391074855430275809927862107697662668067394378981396822596535491045979647956827176077665192630553650597990606683,171958756179494523038197155740783631714263023990025867620992218636354768745642611182494311348714099913340979401796558075589666652,1408686131614033366359803723988728613201850436858723749360695726294062966158750375650147786742473726031450376458232276639131753359197,2356941198758872125164690455520918898820440483946935387544313655732149299355882475624381559741983844086208145392513173800161541990238,49043982134685890439944466881301188133980611580483757622536148263011049076480573438699031744287306995743018161902680880702279991405913704803620554000489778526660454,20991059103942202519311176237888626915758199686522304873525993929877888606898407768286608821218861896456204756075093965252483,20991059121181031443977476315969615226030688877621075357364335858060426609533816668975588607859803846138420022615063721518980,4660951425692828050143567422501901178069251209119018763070806266705349487202131980250213975483152047789942744,2024938602208856585246176980506625604861949917109095428840940783176810662522140915131732502489,612000140056446503141550923344544968719569205502928058777217298799428149722123800457092065931164901793582152361486312,247184888150252747166414658752706757115562122176212938797730536488153222231825120974645231,184965829095951555981774857286014126345432714140743617347707881331472702239692427902473613103857081742668779735937688576859007712730261071871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 85694781269483075261376559010200175237230380541954094708971670201231188341938048615387096984243431036543443922158222674311444157558249328649320361520054032406213210299832349102345764526712552800363767451938645151891347168783080833329074820389981221434028838431115083438256348924852607217738033682579026791067010923221752169986804978896615760586687456810152903848811812111812253325223122612952842890903980009985982643460595765610473100512141053889499938138197690430977223715662003590235023232978810799346661895225411183207730148924431656246592442713961934886957171102252670710011833142094192133420846152045559692407149328662561355744662170255729804368877193759858726329337211193633639207983167496172897023364687635836213371128254623140872220472962593194918339286980460265471280316388324615139805060877261091104026074018502260988188676965566446403132775379066750320292301528087837226983233695897229525180187984431847723001459537433338599366092820339471216558054779749237697154929230243723386688427964926878053719380807198548543085348604473991298301372185082858843629445789516122083825106411870044251033635497188302524823240896885595698910734601892020675550794731126010561563862041683157716791785741528908921556882225849616112127354646641794111720489553229573408330441099746929364244115399433752044458931505491544042590851161577720138764149255902045466979265728978915343582590641228798082143552632119337451440706095636524318072174952049866455446665771304716177249733976382375254777809671826652731759672899287910919039195291287887319046436529672814329750295692016539343014058150721267301841405311640198300976094633213840052718363937887704051099428904662324314903905987133504206744445473241878008492963914038462119196920328680649861332613667662796956890002164739215965258207247209729027078833954387585407780839858268085764537710605532314869432457753686871694996018197733767382217752618888693209857199487761807041690598831458371158478796310361705544750469567684683498274546669471545457034360329833160162103768794715554757567334844410715865253378818749990311818143259018834163120185907521226439404093838152849323105956288864607287861039863174407982336580436889015846974636122613740737622536118985807901915094705756669984318904948305960375336831818143793952742873511162502355928723378802928070004981497144273301004733530147433949152778737167982514452324698747744317394325265983115431791239998436611525143472128098681988740788036810392159091388633015511894828386042177940892157704738664300658831843174008504778367012285049042973700739050820501666766483458243246469161756429407834538782247449907620084751324920343942372151190077563441214895388189179214803924370760115574507997117459812137647107740487124916453218101122350231368437949442303206131392265752944827553636884655470440953311632267770956286917812011458749333814427522230156438682534360294824816376794489552735162215807912027847848685661626169626739854355618429317616644427566492114731130650194191814407785014)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20991059103942202519311175964482286317881709139957717232428990195178216448606092466505075676464336362721097828385823194720309,2562385146628543877438656676711066598633860636843694656124287744410251364443209825622103762483902150547850019631666407495,4660951425692828062365783280508817695679925339575287729379616628700966991018974676376501774063172284890327236,312791155337426097103857014500861533133498706627828485155013982599856544004178020367249975844633304566726303879899334,20991059103942202500963187036561714224995141977541021706056470281831967458705381751409692667756457898160949403504817702283653,20991059103942202060589053678007346748302553670192994131304726389470987056813723680195967563272460699860313604001904111757702,171958756179494519280345527730236184562094519726944234002597100079108542752663196476183871621227774098982757567261439375926471081,9119519460973605974202274629115117949969993489551143063872268619790438559400041828526666714038159477292771795,86383317097998951235527954462161175635308213525478500482689494,36030082390225518297620079469611329755858439782899662549553160735558591751045698759866789201486323523555400593476945315670493,2562385144524194668114630124196014310047584027839087609241636127867941434461781861402022320495116660792184229030531279326,126539625082167398904227384348410720933349854026733590619036059323025623323501500528898824624291770592720039728868095808804493296868402506208,171958756179494523038637523154087273246774284404919556828624746398550300244261349853362014547298255718370192140045318482636679652,22717804179437491446963884199127526,38182514128554680323515748942821946297243459451329596836068214536965989168525360963522331841135900610783973845479,20991059103942202207395363642886323314812297268177224300478986904735995470140221561468234676945943596612680505827509475060200,20991059121181031443977476316036381124153735480407838830504605409717326633805725277003324835729286167207596667019015961553385,201347819982388977664456661084147082701430011723499580866962485222664875441496515804740931783437867003114874980506752513868282129658346056191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16442874465336857583319917236714662457746300645610094447697209252208444500785723615415740866035848059365170316673201213149617761877508729354405819513167051738873183009266771088807089009313409277812946278356883000323323706037819065910574579712733042684752697477259281492493023873866225012946291592757943992037835786230823621314581404726952337828794768489998150220644416649133271158030764135065682540046862569351623828094582388225838427180345675184233977226938715463690019542897160537818915729694288586025827601133461796988951036173803250886844680556508909145253112671581695205839540678800411550990753779740196942931472787526571395843569757394342771438357635948073823944743086322876590203328243159965970198354886678593557675017980309594692118068779271213056395810110878933084017924589096835499686066615683542846943528769648623044636978763681714319443267007088866920388755548857445528641818409029902095577936776036910122522921960413194311756922980064993858018218135378693029089599664463879747799498357949141427807296502145827617589116570741468575202307334008821599495853675118895200040011138053348988395014306204502992660254727306357761248233188162904487610762981913132389346166602445286946693056023769554096613114333947473961434313907811917061174125125577557777876911800029767043840092710671302350247043051535205143637089130417750070979368439395437486559230240366169816675459931702132172599620349588304249864289944916587894813344224350539857305539539360807772474784345780293041779328290499118442240711019544142418951424182764502266878991665736937696350398411358622970927234765059733355626609532642650176760041536860995625524388290870639003671987955993137102092737707908125011032806380685912224064963975666676362229978332035904042363192138294004084296258545163307194708503960171754041413423061038869772892753357656723593577726493640553921042905635346024624073192933512227577220846100340749763384618623739484883791041922490786083363626783942898884040779969145669236303187554885266955405897468206358554977191250973192720930006375892212354145903140529788471066905309446718341597910142452921553658098470705152031137703451767279502366477351899663702478931560083311567608556114608213127758015712642190847417723334039996440136814978798477989577805093732417938180330440269300293755054603204313626739115050321280854669954174745803949819280612600118044567704452656480245940538326426812626433308590451964848570225216536348983133233212681940654331031993480055154250848442592095640718687370306816929356736800112529913962840637945618159749197114199869835941091600662293018737070910553007019606892827818661293165529569695997603646505963169494529093025504101035103495228352376414571830584741677300700235296335549655996917221219750496249332995754056643501250711832640190641809061771939711910220297886492440342260869445810046922548890844245098933853555316369548175987726191028159728875621336356899802124)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [63885019202877784415610111674900822536066396940385280534305075701346608227456245634784769250665838926325161765627,10691958060745309499330998484715814132063937742781365365501,173312846941672111408689116687065668726353384567289637663164911538677931585793219190806983860058551593315685665293471405962275582,171958756320728555833273365851351212073042773662339513076471713117166640909300996967370238135704045819537509128105502897778830079,312791155594329311919781899607487954563090204129612848870012790512115850356238448575384225184483876396234044761811712,2384669249790842451347191293280793031379833272483628978933608027493001626502318375715862095089237318461138138994485125967591831087874,2384667895700221500404040402548545141067708882917382120193820659633218811302065731073125270692748041117889097427176158266447336942339,2582562669242502898808769142409814624779191876998173370504518690169584191929120866487155815213484349372434713913189313285,2562385146628635624113741300869613900516678908229706378673326253331961407386615507868728017388902949321671656360831462151,21156353386434583802085403598349542887414577123581700616131677598318450425482984866253175130818026456730667198622602228771592,20991059121181783032739769010463998237847387714932135480514566404599993129734551726200849340751178819225705167372312905886475,38182514079275646619123170715437161812652085281171923296024187569238824781183598783438098465035418595164332075788,22717893406639481161045791279459087,51971345109282871203390417810291333421363858574949562643111511056709816816195467314318117918908404881691493954983902325194331969378740855331233628007193,312791155594315872084196838359604719197343267723164560341742713590951279743783435339529294295143815021086179089034010,2562385144524194641230857792549037380980852292179858722054952384023130948524017909014139326709546432582725479828184738590,36030082390221910587585468283956988951140320009988968026052563632420683433610879870046364606522485808828580995863433456692004,291121134793357533458217373533487180581,774433391070814543455190945252173435071315944577983124833877631876625061563808911998541108930170425829242413788967373461629360455476097837017896,315254232085266466592829354312898967217562078820846335098842259473404378591497337221483237060391724270477074858355497,20991059121182835179816853054448006997465193859373259169384344880713356204607835545573949241933308700188276894694603611024170,20991059121181783032739770377161912510157832236384994863602433953411279338252589115930697897350636963037000518315645304154923,3105559985242443337430133268424500480298875991273622760112772440553527784573746603168071477007471147409536879840074429138777649490735,2562385145877010250961146846065938745277935288000501473052880296843518812901583555880673632675594025592557813224093887280,45618390004674622478920222537434907596908246687683095942297775372927733681869243591626442689942706571446981057106816237611826,2562385147830997679821593686568884689505694235891468063605369530182610213958154516922037368863985007797747753494148918068,2562385144524194609874431335293882796928416712607283546605903494727548485024086768541456797972299677771843579358272924469,291097155236843444121951379665093437289853492854317640230525547376715208210251116842403470114311847739987152645780203087297882966,312791155594304672538898528256465116599813054355881298240341187365124609276954217148452670291656815613437940573776728,38182514079275646619143541075200506673514769576289754252762798404566138181937970528472743335689280687156253272938,312791155594304672538898520106331068339294616574778964619091923371603045857099255780022782923759431409458171376413551,2562385146628543877438656743476962234882104288458491703562971830892276498355040765643077208007595760870787665991015967600,305989589396015418111406435227427821565462720723052838124923964831565793173309526843246083807890522854569504077165713676981873542,2562385147680947833096769071077055012082497325456748850116399632358806917557980151844595729689975907886866692983520078842,765282060425659043352746988904253370517584794075437935561593391714025874364516183477886331254661409207813297264296504817321612018579447047039998,774433390889066040942390605450691890019781808451671390964872405441404626281254976360488935159752651236848348634730142607331999836768344024919039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 785557337316439408055557057831359629924638174070843764551635349321996155399788765857506559758334228134877127839984119022462785727129098164858013619441583895225118022987697411892316210604710507757892417623750073352990858964737503930322529180535560720375368084068471527666553257964697000793496633519084242075653870623534549797658124987026062901151431838325676768577877711057395697855339774572884528815710463446835417160968647115834907240635638422138233167171297549313550800554296984884278544938042210123903555222316601035756335601685750497851622387751444109095759094603851865816735290972222043744372468019754172612428553322915077018981244538778536304737663493911868397442190018679628692020415627844059963604259531803922932988806971421649371115963455846337555038448229463934371414243928250389045879464158721071291765069717386333965151506393662406597606212209097933112824178196572495698361084489421419149470608144044880831377763890497543993934326335270788041012217402305989157851761842436941538553967429669604116696579966177785563295923191539403784638153624286287265115335350899108600215411803527443686600572470970703748765290493733259032829394528780964403309185466411302159204203030726074301490708370866737978634639466432460066483540735646335093088539685835464114243611095020171863464491640184430883638752198680072620910154635287212452189620856983854390621817034306026749790740087085419820534732942327265212904607693542291341734694201366303710040646335197137763138853174773689069642275482070276204874117299507135544851885752331608523471520305641801000769812251349145724737563956535152852841288909879507136597063493043528558355109394879550315335516180696980936241115441677096120617983570061195189186280285836652834028954579522792338394072506117002877506821850191374935175707562635404304181323742990314227583514562447794918936665484606180944271942526698327018199692433205711785099704393311394440095540159876967257909324406104507088953493962025748835563862017867715448271461905072406256170799664096564581031826474959221717394668633561908591802104252670226003409411066274468695271327712217853826990522780946542251600712479928101823235681272465156670314236253512183726827546338198563206907304708051336436222090598718369941450943820565978043909745333565678848991430198152222377035254790852067491723857657653544890701100985707242548438006137407328653345863210054569139376890539750408991837200136821384444599370328759538481948715416624057358887940429534955164066296569151616800717743862698831136496468729803588179841288335882798406610377126719331586409043689924106002624291614123281313245564571587684908693227184803536480561008553120869058407093877256027007767052069472007182865524429149645869530111994998529353244899122841415115112947013467179291211764153643411444673221399290289572472347627674421129046585977626563644536562156975200665897375990903185366518142079373355662603020690068937364750473997140524901700696172449900855821913)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [19960089889033437212155476648668338,312791155337426097103857014500861229569245881850364804800487000374511796032429190559400697742486854953383498698828987,38182514110632894597033510755167366740636549767004578338908370292922321624235807311175334453014206789097323867324,171958756179494523639424052451395453677989783495094913621873147678941052659216322088444794790368827240036991181373590970315156669,295158683109073492685078976167587134213606527271366031064391999129225971275429993362496520870192595415508281635302927089480608958,34401264526974030852446775298763969,34400779250851853524535127854820546,2417939932029701533302725319917509378518511716864374719162155510992662143094451113411459037768949677160571667881085963239537263094982,295158683109073492684601921735953232700907830746813619013361190593088570943858808879324863990704720631859847894297054798416030920,162272924736836881596125321160711030396055319434247171687276119525258881631939059439269839840820852041550052014237986181755978431120975965392,19807763923185910186584565801606132727994097925800982887073570958684436818686617415700764101699700911042597521759456631781310090379898071,2562385144524194587474249716553631194861151571973327281953851905538262815358527376348321683112786406837082097574857518299,312791155557608694684392490047130701072103020940832595388635847299898267852722257619044725668712586576014774242487517,312791155337426108041045173486845919168044474636382750512636490702760562164682522116907916268611914594613172692430046,312791155337426102572784862339571051356639217985693740122550244437082180302134315991536529537310816501453795004361951,312791155557608694683724977802117605995465886510089103077797213724914664534623802027476687169355738297438949123140832,312791155557608694683724912611992887990449304675390025078429361391825345266351335398260123226091828728604200550903010,312791155594331552484743099205327983645059107742998982522948561746605414005003389770987780045195228482544757752573157,4605855944779996268819459748279452326732522641997391122404561267966723092739726111663146843342298092780956903,3105562016171643459427353584681058638412174449689978811730777918094596525381713752360128768527086142902756200214135501729761652223208,3105562016171643461891632364288702732476527456476578026146311304179029643288695474295840683252048866697145915764652559904840077126890,2562385145726703525663621919978581222254058167315027696713769313125350132595916543343640158960115873566035745535441349867,2562385144524194643470602467960943468491691784175357609690883372823261658567057557219881382519643043300668618248747592940,312791155337426105306748143926027164162154735240081982796016296388922965672029222630539333213460220913188317566184685,20991059103942202519333575599154789144988683057992801072068754103700658823785310887510972458825058929651409314980529287834862,171958756320715009589246983790394428037217439202340710058379136731183658672504584412663397412855471064725842737711383100992367855,2562385144524194643470602467960945955290050921134389484123256705599032002840394626300758701628584704153594527034911075568,35534320707622490737542886463504920353011937377871398916145057621006206379750931647050800185409735722758394808497390865198323,51971345090990259185342529431546431377244489759328623335772906579459948659362898664967459766314886313479559846929843919571614031406250446922145949920502,94535325958626162003629361514714294196672606251527308944926566523280712568138366456972300814060363648709335683572358668317187532109079751928,3039017943512592580622784282402254206183481719843787848291076603977286008868173568447617789035013136159002085715597403741670277754105,171958756320728555231954717993000740491436750040554970353235317642976268573679785228952580519042492800546220818244390079697104122,626776343575510317864910515103664524453790239320608015640391646529917416184628463824507079536577926224069257420975357,6344158332953112716107512163572910105169442338656162849864618707089947564645723981918617277103764356517634407661392275087615773151284793563385277697,1408686131779297358554960966115226159886177963622930034859445529371506124147255573138321017156602094615257779105085855788282027289859,37731098487516112014260693198220932449780794790790967446224570179824084191058533326153190108237134336350550273285,7798464258163324783514441793421115872071172055790213136599417448303570982773074579078336027446727081837309193,1707395297929720916567526454407758188811304949836470437398573361755918238338890348581514026593093894902405298608392312859915949294498292131015948,20991059121181031443977476042563274628154198331056487716267332123360754451241501367194055463105278312403313094925792950988045,94535325958626160929302440171941760761128659604975907694038546713494649565610437991427504372782699426421671002144554031135802720945241697562,2562385144524194587474523256450457316140715696816228540216141880347541863265526947060049155872605084737188658417108102427,291121296498029971516866750780102520092,20991059103942202060589053678007346748302553670191184438077285977357836953755133481477227573841601488611246358870172461280541,751348862853106255375576018647930768087079908341296415,19808595726126893565370136763106377980057858426501241926418706764302926622376821857577125697383573326663376133264053211967305733348896037,734164236008957625060172086165288251801881315537188074444832731768428028149651079829145300894008093030611005141187696300929299555799551648598303684820053298,4660951431707867741022454155227893674949231444333220497654488106948514945305925571355870523353717033553472969,38182514108393149854855706544609924460068105488882932841673720758022332523272015440123919271719008844415225671158,11539956796275610023816268944109352409777806447222822762053802975289634028387470107276270234132920759508960647152169482957169273050607099,1408686131779297358553608058803637008615711677142906364135397484744926991803589621944598464569192064351598681490176390885372302831103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 19121820291685567148141851508784124640908113275537581402700290818195594830609507994306071538931160264224191044935872672181736157619727698081265551877953006919118051096946520040929862035594191002004612972686664732649473308660670989091581827767455781904411185844310042605432460165862464628120682747889368525878503067147201015861816125499446953064788318572176695141102761763255975641506636837937940077006161372457677013041250261143606211953470772254852729823737542733010219677845726000634702923465222907312312461023553953373556292052916401963200085860991754077424371307215933916380681679167073417613792226602357367479567974750041551942185137966296938334737839541144224460679308775552264218609345967428360663892441147951728617766797825595408402690738327473496074191022716614836343684771353241350441129094488946728935902723509968008758892298306347371300614929280791506603717222736446043185134168908419189510580833718569377567654696699872026697288168370247572211674068963366460668356106637356415610592472746561768086409070408163606883200646996270677922805792418604886650502278316797161045618377258626203552669143371077903753466764967338261273134151272355458749807770940931554872297222526147967904993262152091488420178092639757005242061306377547975972560796474927679623559811575244178062120655627177191217360997023204745612873183971377783900815613364467945553420955766966096087229766611117054573678860807991763447364124784478693968482462961976482663146632158036763982013787860128157313473342358695261332147334605872282416348962678893488441617669599510613843759476981923697885105923017170735553252228560513431403201894750566534526298986446565920822976614924383633403297572348441357499819226505319028395689409364915642749156370667698122836855379925538211319667648178602988984349466584069672259911131443541340160723601086853445892490848451180495121331039115914197012408922253924149916516108886371931121673130369694276792479504169327756304358987080859943728903084569017356581866115651083391050594380064340374948109604656066384218188012650476615021547335430972184073993440151219187566976907850486875006674565977033335547768780758061017475942495243585206763789400998369785972273841780356585118101060397189624153513917073259286633097642339138159943034138777583971169064041026157921066372937593710433894600684545221335744417117222452157539804134341901997657506150683371395325148207631992679661616978877653779808177554340751012211986641948097255896618985076959962633650021089968295969819709643983509097416711428479986544704464345306886541928608035689667144171166060579458562793832914144797609091464095605211634536768156531413903572928969305048499309398784850217432880528783521911940902991279940024975046824329934225107727314054627792305409907760402452291469918592537280719864380403829596938389107362104308069902428855648174791283211941397837612611491291982324987032781091691525469446984380814256066582779042721919423706225175442932090958881171994385681670457783758006312280732266934320423519230480112829496193423233325964306593368342952031461268636775934968585306224196886766963961622260993892026000581760088725827798138003809788503727803288)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568963797081644037650749394020273362851092618057315891615394388033204072226231640272946872299747551588327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 488 s15 11776 (Replay.Compact.unpack 488 11776 18584913437608124495690498296325787412849157138200652205610611574372793051970151621998127722979387079257975105930737069395998396468907146078113039364602910986394643007246486193860109017321974751974720296671007410407823140084787263983062799786643208227532736051182524573740594248775288047202877557885751712663766896884274027737905111118932116513578230326544153767708394415849113973496468103182745902089926645159224041427753773246825977548946029033562581300713484663209748492053697051717125877126504412536902352330411302972340935751604031149353201336463306874523339006139053762395834240681643217871084101922910145499643980198559046516219456997813348832186606368558095833090715962205634246331479674805888531785911860362018069988680589609943838394461743882719214802028302414201975205635445139692929742821782093633887758952535297423772315285172258127240466579283111889734858191815402265143865748184415286999334647233381920919217639426263648190759452147844087275908103145534740319712385925661178190338117908316512918759910770694853167596084597415013231093306937169509226105422731450100375454843730162509335935946670950378467357632985843608476810845080496485161948372318435237638099183132377414568733663036770626168469267296921639808937499211047612847234060327813114988576860381719108736308285587740457843551915987386614444499537379651668887212845863580741656911062398439710605028501427732139090389802072580001255243273838210299560125875798779456217184684693154757549315802820870118641615208240887818492065988663451067068926353470039103618586939767332565701854943144373909877095613678013240878241994513909376378431496511989234753158476701939660439201455793260612148805386116780980434805451182615514860023643829217247342047840800810765949546086289670105487124764564220629187221044304968732384944178926224739834373373776000429714702449837510596813199328487910899644137417029927614881876118204139206990879621998757507543008653088365918468626270443786742507702354042629195944476638355505470074326365696489719657728819600472092096032835960321631511094934881656864046041812255651865408515975331986908800741144964440564329877854847749721926088446918330610866195303127933059989299037343178509064025952353348904233046308622727049312948952514556496290085664077308513874094390329442856180656479147725505794586995505787410526552474281775504934773795402114826734747813907180949775258356908409560127573641384348402080119052295196747705235881719208030517720548812895015965246084614072734701074475962307519681156235830736489364180958925782769042389691519042975873931806730200861067317373108520339495192157826620341055166791849333)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985213827285576823883474263847735724313348931592 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12263
  rw [show get s16 12263 = 32566525340634699967247370370985213827285576823883474263847735724313348931592 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985213827285576823883474263847735724313348931592)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b40 : f 40 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985213827285576823883474263847735724313348931592 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985213827285576823883474263847735724313348931592 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=78 ∨ z.val=80 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b40,b48,b49,b56,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b40 : total t p u 40 = false := by
    have eq : total t p u 40 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j14.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b40 b48 b49 b56 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
