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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 24740957888517)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 4342037)) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447049751) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4325655) (leaf 31337759285257))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (leaf 4210975) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (leaf 56628540203047))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95115071168557)) (.fork (leaf 34637904994319) (leaf 61026049777679))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (leaf 35737416622125))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 99513654485013)) (.fork (leaf 66528305684533) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 70926620696633))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 4342085)) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4309319) (.fork (leaf 4391239) (leaf 44535120453701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729796874249) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 53332287299657) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 53331750363153))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327672045589)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 846786653651262990050518417430) (leaf 4211031)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626206978075) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 4243805) (leaf 4342109))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 53332690051153))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))) (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (leaf 65428391780451)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4276583) (leaf 66527500755017)) (.fork (leaf 66527500738633) (leaf 61030211084387))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 64329148555347)))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (leaf 69826975227999))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261177481))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 102814874558491) (.fork (leaf 120407194820635) (leaf 102814740209691)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 101717107876007) (leaf 128104447402121))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (leaf 4571563))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (leaf 4571565))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 105015105871919) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642841255) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (leaf 141300197728417)))) (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 118211393151111) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 121510330671189) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 4522455))) (.fork (.fork (leaf 4587991) (leaf 136903762043093)) (.fork (leaf 1168690358751333829216279134296) (leaf 4538841)))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733439131)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4522461))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 125909316706469)) (.fork (leaf 1198399711211152762293703704676) (leaf 4555237))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221737177612408) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 138004481663099)) (.fork (leaf 141304224768221) (leaf 141304224719069))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000856997941)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13691347020))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16644333688))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 105564793733166))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 16912449603))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2629643)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071563))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481763)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3678371))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 28791128110))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 18859163712) (leaf 19261816896)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 14 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22885695552) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 28791275584) (leaf 29328146496)) (.fork (leaf 30938759232) (leaf 31609847872)))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 25301712972) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 30133551180)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 29462478926) (leaf 30133567566))) (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 34160099406) (leaf 21543682132))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30938923092))) (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 18859556976) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 25302007920) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 26912686200)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28791734392)) (.fork (leaf 28925952120) (leaf 29328605304))) (.fork (.fork (leaf 30939218040) (leaf 33355137144)) (.fork (leaf 18859655292) (leaf 20336050300))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 24740957888517)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 79720028971023) (leaf 79716807745545)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 4342037)) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447049751) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4325655) (leaf 31337759285257))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (leaf 4210975) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (leaf 56628540203047))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4358439)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95115071168557)) (.fork (leaf 34637904994319) (leaf 61026049777679))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (leaf 35737416622125))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 99513654485013)) (.fork (leaf 66528305684533) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 70926620696633))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 4342085)) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4309319) (.fork (leaf 4391239) (leaf 44535120453701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729796874249) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 53332287299657) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 53331750363153))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327672045589)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 846786653651262990050518417430) (leaf 4211031)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626206978075) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 4243805) (leaf 4342109))))) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 53332690051153))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))) (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (leaf 65428391780451)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4276583) (leaf 66527500755017)) (.fork (leaf 66527500738633) (leaf 61030211084387))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 64329148555347)))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (leaf 69826975227999))))) (.fork (.fork (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261177481))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 102814874558491) (.fork (leaf 120407194820635) (leaf 102814740209691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 101717107876007) (leaf 128104447402121))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (leaf 4571563))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (leaf 4571565))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 105015105871919) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642841255) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (leaf 141300197728417)))) (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 118211393151111) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 121510330671189) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 4522455))) (.fork (.fork (leaf 4587991) (leaf 136903762043093)) (.fork (leaf 1168690358751333829216279134296) (leaf 4538841)))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733439131)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4522461))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 125909316706469)) (.fork (leaf 1198399711211152762293703704676) (leaf 4555237))))) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221737177612408) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 138004481663099)) (.fork (leaf 141304224768221) (leaf 141304224719069))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000856997941)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13691347020))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16644333688))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2629643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071563))))) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3678371))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 28791128110))))) (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 31609700398))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 18859163712) (leaf 19261816896)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22885695552) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 28791275584) (leaf 29328146496)) (.fork (leaf 30938759232) (leaf 31609847872)))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059))))) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 25301712972) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 30133551180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 29462478926) (leaf 30133567566))) (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 34160099406) (leaf 21543682132))))) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30938923092))) (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 18859556976) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 25302007920) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 26912686200)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28791734392)) (.fork (leaf 28925952120) (leaf 29328605304))) (.fork (.fork (leaf 30939218040) (leaf 33355137144)) (.fork (leaf 18859655292) (leaf 20336050300))))) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,256322381096642822933975041,37193103907136902041603,43893531317140859200334999466348549,513829190448619188720341000,186104251986539797038821883895200616519,43974660955555465882030788471492680,22717804197570936019325552790081610,43567507215594198805125342282715216,4536095224758256227553485590618,32886730854116157514563312765433374896712696565854,40161567950068951842328705229721702,43567269502090665129625028923592867,3169205089899514502266808701092,34400878286054996355003299541553319,140940972200,145237708969,2439314167801031911181859215795346656301230,281815159004971260743622292214492958896,337644439194149424428049649083057311923,41216362200273177183272971102195894,337644682622678749505226878858565652664,147387617465,42269670743487100654289191162679484,146314006720,3347527697054309484932488564931,146311647428,281811264772426257750606996552715342022,139864215751,2991094064391856910206391095499,37929982867170267762896,249914984615784383621548223609961156818,249914984615784381850534671952799076564,212692057929625910616795628322530791665,329668097554835392535778668967513035005,265862232723678548598829126245079847213,34401264525765547754731697400451416,186104252075671479867369263687937560924,43162096766047774152942870219264349,2308641084901010426155525582032168899842398,751328401830199965595201289394025873053751355124289887,43242750948432238402841872903016801,329669314608361220000863092695000158567,285803329997958015855437189731939979625,281816538773338266188432059822844940650,289791500574972739693747890257252716910,297767842154862020708585894520412967281,265862395022569459364472591800288678259,32454242362093741088905258800255350,2341300877963929563555027474510490168103287,25962752089568706389893164498194809,37731428787162574489585518012661226584492777952470452166905956183360854731012918731449345394935643073839077560699,40242836246231324739646833957540220,2341300878207387803441047987334787848638848,25962682735907564155164629111148930,37321971159045143031472553543995780,4437082994599965164110731022725,4605833538308896890584828710385457097185160410197875931056085234916445026970331387732017545931086201229185415,2341300881777161219535163002771723456516488,34887794776707811614253449079099786,25962752089563983807211123655053708,329669071219445976475389449755034128785,253903155380969617994779996591278756243,42594189297145527381072347183255957,281815565128544398711162796566763540887,35374632025900666463176820036080025,13484440861754501845938976312230823882797092520569467833484179439758150841806363140939815146262938,65541145379474165463777885263947109564422524166299032518032227151737361947119927797771452985561956704364016734624,329669314529129430118844100839923421602,18590784860551109256288416182313166711278820712743093815787463457336842705995539855619295707697571,44542568424457712653901311507501477,200727545010123037155373195676716568998,212692057454248473050364196373801210280,41945152189828673927506035142103465,372204367044940739490769006057225261484,38133366589275718217158620500136366,329668097554835392831448998308226798006,1137509385371621685994188157317080332076561649256305080,34400779250852148744550678072136122,200727545010068633427437175704557556156,18323786481060995495989038469041972696953482647448512219544083256359065240272959786866425446830526,305741993383089884747231710163694391744,11280364530980378038400388012060403033425221266563219853763,2911758290802529200292499755460,2373977959347879584934389398718513078211015,3941850149484205748954369036744,4476666848432088471460024291785,30506011848044368562144912618557900,2674044785497858175912212894157,904031575804392245143645056591249485087655456158093775,249905249059177049409469909313231000017,17956663721198028948731476074830733649035038440694290046506410535275479899638050969182321586770386,4605855940678100103600270789056300569767332200891437131219551026449193502881596043108551089983855688644596182,265862475865002157194043504385235358168,37730768169958527761410831600822095513753691068454799983578385348853627387369025795111755719664912563941874799068,4605869374224771735452695195598673702097830213423132083318872403012871771867173520461644835401312699161547229,289791419692923541869961864077247123935,281815158995077412869076046160164295136,30506011848043778158188776342065635,32453915510862602248077773164024293,10544838503802665154547823053070619421558557720623975764458,34401264537855543892709526683783661,42674843479529991630971349867008494,41701287818554711450621881805279727,41701525532058245126122195164402160,42837340469862738669863241236419057,42999599746691952033254819246707186,43486615319706200879726026239840755,17956663709262089075577394113294080927256142807668462524709435480014621224904412192331228838138356,18624159657987373476325838396472065963069487970904916515317885982459064889210862364213404490306037,18357161278497259716026460683200871948744149905610334919074505781481287423488282295460534229438966,18290411695560671149105698216419726166941711022312517041810635786497701731791276055123409412854263,18423910885305728029255387073055323174104380054959807839932325886986590464652566089499844543287800,18624159669923313349479920358008718684848383603930744037114861037719923563944501141064497238938105,18490660480178256469330231501373121677685714571283453238993170937231034831083211106688062108504570,44461359499843887198057040104985083,43650063115697820381099150053544444,45272655883989954015014930156425725,45110396607160740651623352146137598,44623618776673100561448618115273215]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 182335092354141965284261697897974693556906422209306510659412952757770523924848858522455913687383577838967649127364658241052949668455670717422181977812958827735720052921272997969133429800498296616865278203866988655444511370413599408742802744255196277201102229680952502332059822880077779279514758247103091420478700907426321695379517585895153707636535386681649127973158770162405738118986074079860756355156108279867813317684581579733588139814282792315374598475308080138770693759840377402044466068622363366924571109107649042449827904083638620441701639254516395133870205366854555385791390341768146987759336330267206858818596307443894777874687964018440412310980283627483340897346810568755288876536952072853191692339752546590781984961418846386704115573250058944587745988578557763341579051481510694156965776530123906416748426551256260258569600162797028774520272133370941629395797028254397765319917153521563481579177300120445389830856977759900256643669248528252998459743523939790828362510678238859825528052299497537455835591330201971336621359783785437008871807959993055234875723326866008340151104275282064563863428067488216276368662970205480257585882418344619002894921187722225218608845669718368133675303599319104551577179086324482730609493518244600019096512330620505522617308256644089005313082647751057282972325265599958110256262840511788893780458442791788509477409457980729348161895362188464677952584624146213113041358409887938580922318677181019783802254797268777233402947480318085288920902479604162062746264098110486544762821882126207870568181568739880161266683744211183038253145441433657429914358131018648334644570024737902562850154071187124944868643681426026064159279625189081759269177120013382201813186114602271537135563480240571152493194272389960853179170650972484247827771641018217909627583819717427462176477114307515036786704031249734318006466426967722261298386747240734790735751890297701048005785211530802468584837969522605860813549903845206404548075929402574940750412367110700990234396424559552706826210248099818300105264497013030688196937784849446278096154958331752924325696569287360866283873146785139846342779298966237420320454640923965308254307116627005398238403695475975341131909141350066446412889884057612303316526053277742154672487535638551538108596274384863221930209263789924461338660896658582950236401800775325527897184072927726258683045673760776823417558506185630653451221660639901570182335832684133336393488489923463156909853997401979109652835330367760212610034743539275142725853150362061796671397053169845032477571653448105596650605043262575060352812805583657217373111064014220607975921852139957454556940792113356988027377495826702959084562034044133834646280020508412189932972861080181952214732071103280611729457810373672263271770862307592161832903214745051309216817646981386888779189170774849528913701219469889633039962297302375454881242818946024879304802853093414076281092198064273292524899024981885096589815361305369763519766481200942474187511662304099403799152626919263768224105267359810471295054662524732280832412406963333902249846095098020737212319213300187650818617735124115070753720556389603223154639745099416200668543896499235913596058866502834618069361203736926865026983996822168245233204925429726788156365598465449845462762419415731607143746076309530415627230493356792349447782618305138975676634761644587626084512927639835861109993432341719925594357009031291456817880746488203806623422282479818002282791864438319220430)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [45110475893359959425771834543510016,45434994447018386152554990564086273,138791064066,138792374787,138790015492,138790277637,138790801927,138791850504,138792243721,138793685514,41944676733798531495709248820711947,41944914447302065171209562179834380,139867361805,139866313230,139867099664,145239020049,145236660755,145237971476,145238626837,145238757910,145239806487,18056788101570881735689660755770778682628144582153930623300703055381287774550379718113555185963544,18056788113506821608843742717307431404407040215179758145097678110642146449284018494964647934595609,146312172061,146312434206,146312958495,44218049870799285927118155486925344,140939399713,142013076003,142013141540,42918232394773811676058716882440741,143087669798,143085310503,143086883368,143085179434,143086752299,143087276588,143087538733,43242988661935772078342186262139438,144159052335,144160363056,147385389617,147384996402,147385913907,147387486772,147387093558,148457951799,148461097528,148458738233,148459917883,148461031996,18457285670806052376138727325677569704116151680095803017665773356847953973134249821242860577264189,149531693631,149532217920,149534052929,149533659714,18590784872487049129442498143849819433057716345768921337584438512597701380729178632470388456329795,150607008324,150605435461,150606221894,150605959751,18724284050296166136438105038948763718441489745390384613909153557825731438856829889995730838131274,18724284062232106009592187000485416440220385378416212135706128613086590113590468666846823586763339,43243404621879115461828206064210509,42270086674409139736314939791774286,41945587930209488362755018442871375,127618707009229721599696304928916443728,42270799756893072633023721590886993,42595338120010274713030112283136594,44217594224227918884573400583508563,44542112777886345611356556604084820,45515668438861625791706024665813589,167498630502384936122017563281205629526,43893095480028267547037878207058519,44461220852975272587126889360790104,43812342201985809133755960339599961,44461379309302662587322272380752474,45110416416619516040888584421904988,44217990394058842542234905365320286,44867027501375695995801217406472799,45516064608692549449367529447625312,156864157617871972998593020418441286241,164843419934070030979772996301038031458,159526507950930367488157768059916391011,156864482255270293048355539223127790180,167501875925639862725580610421598851685,45435014256477161523720047385776742,45110495702818734796936891365200487,25963197756440607443559670334100072,37159692081219635016118158491751017,5031294213900534324130001359466,40242806545342526425211840545428075,37322020676646271670718814619046508,32291636424574613711617968346075757,3169281252668908119266956415598,4437086614293784211702045217392,4437010451524426632295009489521,3723878398533908730527935631986,3723878398533872701730916668019,3723878398533908756916214698612,5070913132336810622118589895285,5070913132336882697304813867638,4952064843050818288247934423671,3763492480381300689683561190009,3723878398533908756920510714490,4674761435005335316865116541563,2753282622960706511864854680189,2733473164185317259833700913790,3723878398533908756920509665919,3446574989898129970780940669568,3347527697054273456135469601409,4714380351965818014969986159234,4991675297235325671585865273988,4991683760158820886948710453893,4892646137688395506226247963271,4120135278462438794664872776328,4833217762395335503453115126409,4892646137836059539611007259274,3684259480983130226464554357387,4437086614293820249297305211532,4437086614293820249295157203597,3169281252668908119269104423566,3248480404357900795702069695119,281816538773338265745710202053815702161,36348613544294680262278551577203346,3169272794910591342927906902675,25962722379003041012127721604518548,41216391921713714539212265485669013,34401264525766285732600836907078294,3723877190198438993646546850455,30506001937269170889557269914817176,4605855944779595722361361145611337189719919329150827250071377947589888007170888670862932093202130038181106330,4605806661371890595875345654397228456268761116753932808055426947900412482086689588680125060406931718087840411,265862475865004575045682733644121641629,30506011848043777960030395153748639,35374939035030261663501614721929889,2341300877963929563555027906908830953804451,1211770537619304459814941875732826906901362983313956158815322647935724506672388150970743593485462246560421,30506011845625926320801142173078182,36347989618887365047954577283879593,285803330275256584802972368094839116458,163707095676245912167820605346989001079831575925424,36347989610424589072672802137445041,157130338340923956260304210153492876997173915685556,30506011840787714159041206554366646,372203474579307724337596985681841820344,212690516020836410021178806148493480636,163707095806914341065460975316924850280854010991296,36348613544294680244246560344675009,18290419860116243288573002481330093993299442951501144681868113006594810386790738509883835539034820,3961659608259324773984574411461,36348613544293942338457013966607047,285799435537612702230394078295844393672,233962301564954217193286221088143971018,253903155390880393487528392235268412107,2285679205358418717826917119012300258598823645285855608302914236297917702041587911351360852685,265862475865002155865607695309296112334,265862475865002153651944363268621472463,32453885830526723783090145503744721,281816538684205374434173162794622653140,37159860451945310204367207345001174,562238274509227993452314592970133934291982339984231851028829259291894082890236264799707025327383380792025,2253086629737066940446621987997750208022000150987200628292735989108247601245374524052426494683,281815159004974888111430989679873495772,372204042546194121397460360335843201758,32453905642403350847595833979310815,372203474559489802933572223882201469665,265862476172013705378482625205320028898,285800814810803691075644055784470811363,5031294214637899650934769095397,13484440861754501845938976864370531626042195515349936815646215635846868615437287553941753050206951,36348613616830967308897256181633769,36348613616830967416983647238525675,46826839702944776074259020208796829101930893521090981702463574285910282991,36348613544294680244259755021210352,30506011840789780032247875438809842,212690516020836418285482280756957942515,36348613544294532688325962169225973,329669314529129426429441249515931177719,34401432955729326045929113350574841,337644682622688423272516633379289797370,40242836246231619401088478442164989,329669071219445975590504187168913101568,329669071219445975590522201567422583554,11330096293040006539402480719477573655202960131,3723877189607836898926196953860,5476929649892202222477537252101,4605833541863446328963902534507576980694034462463448344207078468063497534155321019472163971306692600295887623,156864157617870762744337563727712850696,44867176101329992963947236874851081,44866938387828230500183356050051850,5358087406120805716087221326604,397739251164516792961962767,19148842992262549350840910433325840,4624255447016667808675142619073820532069193723395358670664066992828741251214354177618829927961745543268176659,52093929536524157817623,18057399240711206556873379892334089640445247908398030999624713791622540771850400048839812610560792,19148843016445345784024781799428891,26449272401930184010181749831209756,289791500574969112473386972039515607837,159521477319078196647846131822777864992,289791500535351403996074101564446774050,18290411695560974691121918179841436299683556408477484435147681952384276474522126962715716548858660,3971604240612295381216374362918,3262541932809333280468878842346434647481969729459209328532790415004459,249905249059174629048298761330619093807,269408099157023010857464874322448136472502234062623537,337644682622696886934710375181049500466,3836087548218650282393803440915119821295817524,25962128096455789640779783964758838,285803329829580036330057194135986017080,36347989618887069809970807240135482,18323786481060995495989038800420173612687313770086092325831229372845623709089637241524547488617275,289786957275600186021736869247859725117,212686865177196978851373818865549480770,200727545634048443732645679314963469124,181245383063859461870383145730450198027520330601287,2373936748168258671530386697252357323494216,25962752096817538850997489246409546,35374384433056663080426609337602892,10794834846150292915268020629002363708123714381,30506011845625926320801133582127951,281816538773349146078086733716388057936,22717804237470210811408947867816785,36348613544293647100473243922862931,3723877189608053087101741962069,372203474579310141894088338353777873751,4421602406377554132421729023018869611499729451994038833966577172452186,4605820099840343658624547328470066965531173039617041582049134297478397252512888040686118708088771112514392924,1287202962679106736687261877917840783126101621098419043,305742967166545125882749791263095395173,11240925983341441521007394059237973753093755751,1377018814961397298710094143134070100016189727008232296,3723878398533908730527935533931,30506011848043778176200975827374956,252563705030939839788697532302248219501,353584951561122601090581810463697343343,186104251956814728986137381747525161840,99640555960142467707419937048280584291007287312212905751221107,22717804197571231167230731606037366,305741506674584039602324779197553578872,522114313347484838629856675523962974790201031702281892197332914015411281104254155577451651119228622950990726497604482,200727545634088345368512906759765169027,32453885800303577860326058170487687,22717893406639481377218565876487050,34401264526974473574346300805321611,350936555684355638941192705867319153549,329669314647975301553575556216891380622,36348613611995264102518327780742031,41216391921714895004714603023602576,4437086614293820233901189403537,354245183993957794326849152608494523283,24502874167286566609022247913329557,85508105368150102447628187303475393256966192436119,372202663164052316589805480618274984857,289791906767859638938543304787067802523,212690516020836410021178788556307436444,43484089617517742749910672974078077134029203805088,181245382982185712283525437601411127642498677511073,36348583891762914624417102766183333,37321971167507476194809173950993319,2504641069548526305335372002714241869419433,18290411695561096167220468982991593085135050389420401400690184233953926036252484755285558820639659,212690516010925636152086164764332397484,289791500574969112473224703885473125295,281816538684202956582497904731738084272,200727545634117359588183657859957330865,281811994919364948582176132473665360819,305742966938749651101484358611524522934,265862476172014913714006429475520648120,34401432877147376757435356195066810,455767690506018993347859389,40242836246227044608562604036068286,34401432955729326045929121403638721,217345493476513626241865290424792006633164501327468445415485181488063731271135674225169348,26167181891852405565043776936684679234315426263368825457907123726432173536839780307912,167502038204720104756529083238304879562,213358294589640321828791837823978443726,281816538674303064078745417750848738256,1731605419795438502361899891764949398694729561816537792749067418603219186016239746700486153170,25962752021862366931282220647486420,30506011840789780320504644432991189,168167544767308587316338554328305767386,4437082995780556760637812773852,291120890849837898483404235236615853021,35537218124944732582975341588059103,233962301564954213651421278132237013985,36347989616469661018706706166715362,30506011848043777960030392468411363,30506011845625926320768148233294828,233962301564951795799818071074105234414,2177945402286097666895687446139895498150895,30506011848043777960050183677711344,281815159004980933183323050765439996913,34401264537855543892709500912964594,11196084899592703753625179035773596831058367476,40891804034951640327678826399929333,30506011845625926320820924791428086,670544267815005937090510098817419843313285643547710460,1125555034958903081459006427133241683011721240740107262,26286993318060046896767398479762431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1857907375181146264260314751929598413532060031038665739637036442591967278070100035574718711410425925807090069167623371055436863799617922834601573700541069633203072534685670688972063887023026588599872272539998863447947428156284599560481583151269715940509659394770913887793760295661000439012562753898747255904429126001989719510131017092089285515596770666191042966018351194745994711286090568046638177514763922840001293342829768772732397595951525707921333660092358453209185743534584076708050229958209500491939947688573656719062993978355236202100270216712568692695679605944735627878885258894758171542546604019828046759121090133986412007454153854475609447880156875402082676294755440353082478812037257130107729936255397410215602683084478501186149198777751452437018273337368715568446957058568007622147919656901632698607110397608965105935152427498913864256239549601244450245012816313602570527967870549507396784289310663686919232200465074389930429271796093792178376784285929462057061278974020539956152426163212754031008629921177293838399776927614868955560744376961221557052202625382990358589363717800579218111239719869831548861566001613304286982309265761319588931141578849073734982377014044710073445312965700256522848856181833303267229647229343858795558437240783474637983043118592910708326611223651376719782784389797629838212009524899487294484820565656589211238962579211456108619200236600672803866699430236553924909699653105513321171851887961324520559907355883541364046781151065310185628493395147942221214745986609821664495613547268449094202799427383487545169188125502399677346230761867571415744763835964965713445894177162087691406140385619576209250526569743575618065228365909027467799010726682106116306582062337967430516210330289930890898180423436700238026174789180834702801538642805141640362599996167832372918297334757775647935779487819111610606378672254247849253113675264343354339746973897680247805990906283051273636657873460759514366391120895478436015872585851085506624650706649291970466348979496279794225194964801396195369976349997425088314027011766477460849426489037758685958223293305823759553196345572147050382821628319440485586598049954043758489628981208675427369627332536442358055188203764508076646318412781797388687545005347949560067677142603565962395161097925027524484266634142574757812944139132100728176913386655933628639727072593531283339549256033373844178486277566479058982642021813284998988400962193336903917623474216319363976240042050805702251668827923491456072838780559711136955354678921651439988905785432867763092157797786211925006249729441939123966215262688705581802543367842657595060474094561681342566226821670054092216329360174916778195048134555004179612920715600989333509324619093317750409447751282607775883819530766841947027037094785958866265695071701129506942796510167161017540581350520313219479355461701789750150733459052493220488914607042053171173330858421510088170684261891887729469674977155887114054590273984791652677862056638518431598758624600435194789432327377428749895787355613427860914941955658520600323681658107987154489888961051469468237149275469392068512495430709383567096275998591537862064913210727102652164607743010057444555206961603848339170518606516672854676577541510296473899865105841663666817222091216908006130672303013343934029313221958164079135393709124176296017210858180825392994434155262980873267819358667590641530291786992082159279813147819953986721911335806907170794791215186365332242312258647575076372031325123717183246847287560297148554946195278223221699186881391789750705204920572776811055644793228097790405711326674972096855585722024226156403317036133687648141873628275950785333832830691022235625131223197284800387405171766115455809316840043632740999830130039876069939478333443867100804062354365518621033961126514743000190514531955580717994247991270528002014164380070770667245643631074382357863290571718019367917386886992423505365890706522157156179906831071285623811876474876111553276213551601580771571201924304961004924888585349635163029936951791019003723217941494154261463344470065170790191813663007150256656259153628524362009647604391975126587336036480410690868295899842035144121152293046299068905241729331327492710805073159269700396295260774)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [562232258468248363754314655077786676790620253510001563483328484851124570567222850180679328662955531998208,37730988388383820779939118804859501079361613281442359868729958858557328426115693650995718711927238068105699431426,253903155390880393487528398838243988520,536913062948784509786188774286707326692181172371673210113737121780011558146207600350042724278133613542499718139778138,329669314529122176121204561909292471387,904040344814216246511890287541567807235314452946588852,2308629781919647840565619933301245562066101,40242836246230291289558373325345975,3169272790188170816862733472953,329668097535028352350492895297073059002,2896650335486922270927977336381814061733052,281815889647099267244372945263656178877,265865153450081387399248813215248291008,40242766921589419978316412020593858,37731428787162574489585518012661226584493109330671367900737078820940961018159035218007814211613097731961119347907,265862475835275876673440246468148991173,289792231296310772607553017854593471686,40242806545342525866765486751487176,212690516010925636151978058582066205897,30505942510100885079679265815663818,3723874771756197643273661879501,2341300881452504015382672551962631566988494,2341300879343272075559443289259857728181455,309095864551039374743010165847710109602994736067984113074050448885763887063169646081408371587091396431858759942051024,35374939035030261663501588951110865,285803573386873259675482277098955412690,351586728002387962581041538487933834482,124841914806490628605630346407411156850119635999013618688255654137497402648566341919610100,30506011848043777960030401059362037,18423910885306153010316689283686015784277790825317772460611392028190359190166676075029109209339127,2814900154965600207172963535608499517068539,1774997241655212254364048418374820850406657,36348613616830967290882857672152323,200727545178482882498184913062997464324,13470597561009150779865771253335516076518249733,233962301564954213651421278147269629197,133427139856,8440637147305223164397127455234459141977604284738117449312186967039524365520864675476151657537606298515576081,1030351761583960281857444195317569006127031839657343951035696004527186905012291474565335761488258207094034,265862476172035466043487901105787507989,4536115777825355249546074101014,27422946905149826026989546490664216,37159692092101738334143883918808345,484814970777868088527394074,19148456740462739592814643741037851,21905774882800077508576728058008860,23853123972658047144816119916893469,36672854840491326993900825301062942,40242687689799242252896064964662559,4437086614293694133112160032032,25963197755239945819331059543708961,4437010451524300507314308257060,4437086614293658086721343984933,40242806535670677038394628600501544,4437082994599965161911707768105,3723877189608053087104158897450,3723877189607836879129082041643,32453915507237153225034192329905452,30994037522091017821621812698256685,5546266388730122256313482351918,5506652307472990087516710376751,5159845313771883211573554451761,5427395123654208079483262866738,5397655544949697129464526443827,5556111869978225804651614344500,5120233650661538181613068162358,5159874335076400882013458011447,5199490834480320189646515672376,5358043881839388128300522247481,5437269626206829298261298419002,5278658539781617894542712935739,305742966998171982208312261200453178685,34401432943640363051731204000978239,3723874771756197669658719720768,3723877189607836898917606004033,281816538684205374286563181407927276866,265862475855098636879760462186579236163,20446610168748161147707222080230724,15577821583894428108483968178263366,19983776327666737325172204517606521071232881991,68632601868802245112243028807357039013221437797519173793206226589970460159103087115414962288726938952,30506011848043777959997407119578441,35374988619123491063346348387079498,265862476172011286936547585587996529995,562235539778252725703601383606881955651127253718682641245667959949317657521884267603016282774420608292172,1377018814961397311337922372282001047773227418799969613,5308116408388396331776202835703656451886126415,12163153803728328577565910284213934884717501319787528328528,10128663332046335552761478538107863562824329936986888140835010240255483658493380089943351244435405921705563473,1287211731421223773748432406832740116984855020166190418,1287211731688832716795413882423629771671471279035389267,951960695607659717670052208485176589854854582990992056825498089804488403370498297293978021308791398372692,48552154674371923907927,26531432309144729765841176044214089029310877545691101618141838553258218090315756901720,25802931474560081364246377829155269439319974981046549297672408899606128983363803714905,55635704398676391728474,27422946905149825990960749471700315,44867007741484650152229848714679645,44866938387828230500183354170774878,44867176101329992963947234995574111,44461359499843887198057044671305056,45110396607160740651623356712457569,3169280052007283877461758481762,5546251880586926886283386459491,10794834846150292915268020629002363706244437348,168090530201500326967235255770181145508164921726309,16772077008469367557939073700137227937635112294,218001829662719371528303426259027858791,2373971973440353332822661843203198518170985,388070205934956382462776684,30506011840789337598651277476894062,8444846456340942566706290471447655236874446848101298996123926520026004144120405799181064484984176,186104252313359593744520944820638881138,838184349303914515473806082220227423812028689044084083,2989201167175623515244817310384571209028981,281815159450642974103518793608595772790,41948588736767976602444545603507576,186104252313341461628114156462893438330,30506011848043777960028198278010235,3723878398533908756912188167549,30506011845625926572969730588185983,20562811661017478348625540043866176168556402060,1022704966094808304718000804307251872634156565560537935057410360636706901037032543887993640333,229281251639507666158704605514792536687864348721160342366766518450456650119901592637183384,289786876145961771415217476801295685019,56249648544222201684296567620952438580731959183344259070793117,5568527966194810448762444442646969830677850200546961471280678081330705502897028691977545388756914888401619677143259452830,42273107290426403329227701624083873,126048701014703309232927239514461033726356615969545242200011595032518141724820863361920369812946032037,2510123466684642972023163642691021133256107,124841914806471630361656490801608394051286466229169645499545104927864448379134242494125484,1878272012398448229832022556842706801870382707095170189779857929539322357279483387549938652590,1032604903236884426484438395227661580283515677285123273745924233661317489780909020643542570705554686612948,1878272012398448229832022556842706801870382707095170189779857929539322357279483387549938652630,306417559684074933985653222376945259994,229281251157768246394898259801476933829260522539738847089179145680995412655272547540833765,1032591779732527574298679612183763377628165891617830763132178287668485016918865824623697545315691082323452,107069113260731860623390705660480333144379652622181250910754303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1350665981859323632759911512534490832990226615528069546808025669174302846965201154333940719946489872790106455218652889763679530051452245917136609767491987291512532352122540225946076349493723691382676556627559078313418677177048029521288902745410085092915533879383459248470806486114368590280831099756976218741903285712232954012910057514264486142293036214616779489551723419771682680237006887925131599706490251942080609583152782734389557292617014899252608053887874925860537097559460826649647845759342213247573002328140384393885394293485660371273756462631026210585555687608924294905421950061899247285026189488606892726695438200794509409281263814887187246713633122507936934357762818777230591541651140999776349519781160443773385311865064194264168672197273674968082258253492803027679583202251848832048577067988107080510717093167129653746171006855910432107975879211001313994563468553059054008114134554555134048465623638916126606162384110994424120486624838048009223199320878564165750475174536341549648459482552095019248331484870982154799342264212272026825394128705524092740075226277535605013451501735644134285977444627594389989316729006030137327325084237110177026236224120201733062873961353037529153558508559734420745575550885663267313624231092903664898077453019968226922548057268113424082780147786895552720062442714431383321170884007837144181597164554467413983625728005506027667623697749142371265369528669814475951343060216085072525943750817988524984145989051990518427901575189878111407866142440218338174671392955260613656344278562971261176348436836931208986432632992396266672668400026736978791954807927505786237926436856725666072159085135754254138402433136242605980471646525412283405866806681353093624051159477932855913356077678899225246111109861646121428293645239080094943009948827017124084121672974351178019647656101187115459454118582053507168350557940150357332298261555568055236642241746751367232393027730316504437828147259889255118459680150272062314193791136006776573327200250221258208811655909624372301973002852651563645887755798634514040203817736697355766435470846892289869210708174927128345814975760569195937775843713058315581919671072501275847370257695371655845098378396806229000931861359105063981923828358998690117212361425560049306222885722464559483026528151789325186922722803008409481434086999764458446472563207852369736498703464674098934282734571335859448348844686614497899337730694048158314140224262971780265971111881233502613504469821698985725018001876989536796012116280328325028080071969402247637955244829515661634982967607899712753570867244110828815629576657098469414252361773761670466153235806364043578854499566663865288416741198191349799175943369317253507278442197278654414266075414276036963620152701007937221295059267527934766330240952660709071323225934620482075373051491332023557158799374354048540728872381143675870190845517281149469358685548115316716832982795758342622074540636827734494387220671666140414397843238594979701304038485190251109590106030438657896471638634415661529692117919494000964369530175821778564722079720144714920690887548150838391825064003338395067703469117632827164036561230900003208334428612930736449989136979366375031534302818790633210295654830845651191464449982638184421079149939067943375632743709472455590942801636643299221145702387578332394346047562059967059075195972205981529522286589790748285009997128618541024621790618348895966586224730328497421250450840090073057077132491542910632867156085358)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2989346717722311419868467901540925975238300,69296061313588149359986279216922361921583190127728711425022318973096214130698835071165521674645358459844451997392,8377999082248912391754453693136507202271933125362768425362967516977737800569637241440288971200427,2556573416735681765882394025500932679725464962867516661828310206177316301483659509285069555830218418286124238603836555852792369092607]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19767277063402251167871919623538773459030014590417223635392156023408916583427899051574986370135583182659788886947792560891160879892880701091079236597582107743433283368484277210762064624290326121364753159631834692039344439030123364716438215271134232611305116706690332207317029617596061752165229019277620135024546456171286772706508258526919697378870317585451751832030773727485109715988333750497621583479934380375359266919792482793898368325027508697777777565350859696008355831911050011355643155756930341344672069894658960640097957463141712974094552138150970013944111114402049573493283289545532143707919445008722904925070718915973561223457661359267755231397518015037602458442456139280620183293300685084989125340871625313772025202195038767467079197144734187056795232156634106655551348146158108863662903887888567808550979897321478185235662603737761669438568573994616169422031689738309468097904949489224542850979103857334148011495633767673097932492122538466996368622940658955249476753848395466421799409541404787951427552869002769792754982831323136728368897845979285499302739733284182724562586870518344448391709768013619397976647223275273549973089416814715890601627106719862669241589897001114104814983035399631737518220208375971462173437690573181870449456214717929960824295597724587441717983217194332072745469457367622232221024036489912866586575469511995414115569253823359994559772007262302487895998744145422899054386327474970162630171394670397690027286159182046633762672513117445793854045591181799305415501468102097856142702302525670443146303353078667224701036307222665254832992409560497164784630943637990227992181066525312434374548916828891997793215161630116547395972815378823377300967285362469617088581701249100287662553252307039536793070018130608226042190599147377761904164653420807917428180188125120941164426002093394907621666028927743424741122627066829983290491920715173005614735178159967368159646219563830223541389171973943040437075204292110728999807077128179536583900364931719307907486424973207791531043457183948379808072433042566680932603479259655809170535935121000690423436244096591078345489667941476511868370467456210478557641495785757829278074751180538975962964758378337495229559289472586465246863081590671646039126264105043688078760544870310362040566945786434506853687472841424320509034659403672455199093112387937722704906221438711255176527697818109910101885610058061457241296776839191315384861682971553501884889016309598699215108581133322875625898469005487764185129743057536910732392177363916227162497908305712712785736070032950304898118435220492232541715476726239626100825611373081499306195306248136460666257089692501672077823002952318630200236556524440011687674773005853530559140565430577952074850114027464416928390424785018246285468)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [186104252313359596696414343177611483147,8378056120748887347975968385774251263766894925815184801346098493229417606320991422931068760397836,8377999082249398222039911646793794624930068554983839248871288607436489282243909875503731407886349,8444846456340942566711718225630654433534926738023581241804548550557206045559755373431435412936718,8444846456340942566679150596199304127692852274867109913592514025639225007986340354004766633531407,1022711929409460687063131654807942486240723982706336605075140863976093063353658077196174792720,1030865046547162729274626991384061467093330860842508323554859830413279520147681549354663712785,1022711928802354412592072297938097663529527850596662438479215132591852511080185342821336389650,8377999082249276716296776747496358745490909115176057124331462907952454692599294052158004305631252,8378031676317171319317927239260851205904889633800887107772118135321231889068590460377466680416277,1022704966094615595922689972646775964068144719121744346502784711208441537024911653109263800342,1022709939630847824860130765549084422251483854221131705921236221807232388280943955761370535960,1022709939995098242152454966346483529780893649216582988243512382041947215106988509237347129369,8378007231885455231359861287753536149255510436161869868850937386821357459290162534172753121810458,8378007231885455349943626530859010139357735369594037486512162582710614326205355985125263333431323,135617922992672959239844252624612515925940521813177272857669333068591697119827422047711449188930459676,895966529906862859106552860909208193132551516905595830757512480197905754125338383244503214516471111096349,9101164750077762618104251330744630080070504150284053673491823625235621599560869475860091045943054221368399902,109370914238232844402412272466270363117680643089634518280491765912678227299046510493282646291798038562,1137859509208584515039797688295161053959355589955644796620759055126807326630908674348171179279463152916515,895966529439603464328500769327413586676351204824431722161591179550130447772164272964262860818147017496612,135618089907402352421593808113302891134530586362427546208389384559368598844476630960056744932614641701,9101175951535637061940809532095606008052746423870911569748119862803165951741718684466259419045734851231389734,68632868867187703772721614698603579552200962791292486493182448070053785592901840431663234591358752807,1254325688354946505507730033595644092342169233304861204206080117740368282516341308802925417343584886888490,109370914238232843309609145733319375665128972860090051816237934075538033587481359700463504894548482092,9321351819217830380669995677396407854680170100146881656227101166539375475478515272984321800945283437377132589,1110983392521440065566958624366085189074276541765899245473613460683240306762003574642001701197985675515952,63885000854885028706080072550007467487066916021804202958415441985946321631037913366415718131068015224327483725873,26286993318060046896767403043166258,337644682622688423272246417401647568947,5568527966194810448762444609696144592822739268564967911916256892565787864118233497991142412931800555562732236886271367220,281815159004974887521045105129060309057,4437010450491282843585693620290,82522998042045618962953080046367864488509742551195015419116152351351973048006719444288672881279486045966830442563,30506011848043777960030401059264581,1644360053834293279819031520467931030296647,84326678745615922881972205123530837276966138679105392807537126605637517851547113495025383217619364216940851402825,212690516010925636151815924593944467530,153395109012210239164672320916980962807506457009586920166554289492388632383912885112340001963429894233,2700641055169211539279876315016958179711154,117292286481190465186239730601493258999074299943244,3941850151993125098955074541908,13484440861754501845938976312230823882797092535535244599752625322163883528821101262216564386339162,1256612733028250377564020299031196881282970965568292541343011474649762970644363331100935333024093459749212,25962742118342052648240021454494060,3169280052597579674625787304302,2582558973500649538822886541054308042370597591871224560514734821921998268841576550442902264422476710781738976789714999674,20447105414891166189249900288088444,401749181222514457928196047411593711251788629916981253416292670903676321265036353652266266148391301870302557481960331366493933860826332464194445703764360335346014198144,73348596419527750457734,156867321842132405853503949265734343048,20991059115024467975846839666937993247430204287036080617903183715497882125023167741980115449787248586734074992995263697754505,20991059115024467975873718244282170485215836873779572287456667476341771089351294930519635759706159917610587940549405750434186,20991059115024467975873718244482419269833422194004105572410062987085774638322231127702170910439493016902522992114058446084491,312791155594304672539899882184469240527590017315097265878665350595144674955741741630828097072332472806881193325861260,20991059115024467975858040031287174640359520098040126462463211468605132091577931203995424367341231890284856849661157196274061,2218307714052972617448524406974695562908411519331187931585998012119310511154644240187413383953449428553351608538187913834638809864590,20991079307321330934404747317531446773276773023868282460265809715668861786646173723214470262384183580087866957212968659556751,2539937398570936700435125599204065181733793511053195608703476783618876565459885228919229344577919588576982623922350507511313254685072,20991059126106582887113189617362457808716341527135098433051320738124850889980196736689002498929484507163164929341323009431953,20991059113793155282236390769265573253885255362782474791002514037665726760248665819994995704443908112513981921309395234429330,20991059115024467975873717970875829887339346327216793897753996807195592227699740377298309958462035017688597537610258622552467,2562387610756998405077064035071400949504154224024713018679832893190648101055732514870304842420650934299778534790892984724,44542429766708175118392358800038293,83575145139286819514812746010848826839793110898285351224668637833544342549808515860839579867626319409733023078807,2024938601844628409081685216591292031935752055066651637314461744585815225197654657178773789081,40080557174451183692190109838809498,30587973412387928988779165713176989,10055271375786739007077241042642705757353216654893704094066352258106036199965994707742780502157083043305396639,2373971310124390039708249346681830655826338,168219464888174680518550085329986982995248639494846839500147293134936837151980337198604519391424433318035237570633632411787934408710438361507,9908476261538868931818105209891721371405642154296488386125739187645087701618251748273911580941948693976488357,40567315194272303165123300609857958,285803330275256584802972368094842263975,4697649649855430630437980384785907655542256703861003252305361107036190227126120374883290232634789317372058025,3723877190198438932060203424172,281815158995071367797147947480680503725,116206239724957099510864450883032157072395598183891671161693388789242943064720718281348297404216809905,3487739608653352644814476303991123852428101314953889740948276183590206341006234786004538702434114923521530764059695933097546431021341794149987726513700660681143,2461073627982274156413220053290375308220856,42594327969402321893473695348595129,36672854840491326993900829864466874,36347989615260735199092076455139772,11330145295695090796410666288185233365271648701,281815158925745516080961155106438650302,30506001937269170889504483959413184,2232717268080573863434301695535198420682798154597932070964655765643767504465312323260704922049,36347989616469513300632329734068675,289791500822561956476607513468725762500,9321345099436457348826532548753659977205247274222509877868089607532299305085902749914838065620945700614085062,329669071140211768447159828212205754823,3179183572912907672899575454157,47371563053654512605646,291120647708517916223070978193435072975,212690516020836410021160769756261554640,16588297014375256054043083332779211603838785223033731843962111950003511713076189339972768751196625,348932491296809660466281005539713423827,281815158995067740428888890052562917845,25962722379003040868005932969007574,164843095365997562055793276340720114136,115656872675160770563410820334525127130,206930441918403099471372685521147214958543104935038052417628384452268143869448663192156945157935028152227307170924136162541919487847952062939,1408686131614124152278423884332847449634280586466187743915017618738649889646997636701446674904990327867757630694918854215515779471836,2308643074767632011754536439023543803714013,2308629781919707270153823796044928323426782,11403624619292055418969203638936474211744046372067039702128464273393527405015064503282760254962262471129383728045517158385177193098287586,27259933143729378167435974259272908619301780110335653938611268206910307197267710089702,42269452840646544884311788559407593,1137860329494364051685703105993639247340371313422652422656651441930781129182034879552034069680553460537836,37190960189314616564205,315254081778509806898878297570821161362789922683140344605815797533042579563159225793731872929206312629711866077944306,2373971310124419751478118015423057409513972,28559851264043388645290593989171701,5476950207681667727348360911350,44461359549411616743750903688960503,45110396656728470197317215730113016,135618089907402352057343390820978690337131478833017751212938102237092438609761804134012191456638048761,1110982025155952435174289670428418266949539309321433429166527712419874598791068864015428860500450908871162,3723874771756449818464516479483,2024938602694605344027492603875792924725817569166845444285575676327824355980690569582697290236,34888131550802225155689387042216445,3723878398533656487157964773886,8477333126528363022181947400091467748970824901002512300473295384750833725167841187439313615279223861377014271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1082765213289354282165735064939575701675519987644681331938735923378184528153186150445410552318498514423649194949148850638645556986266516203466284904339211955259367419763477408976997193154015577483739525718829384214165138665338415158220091264898499156578011350264214074121383843234965794172301873656236924324346236567085473752994297969553127331536082152398436496552030618224910652689530078700416504656851231164837473410207966811624946713304551417947309212802733570178919105909923584059007153708455131947359869402961007776015414006766124712591696825961287223355922299661345023479467900936156757109497391972238504247722491415638673088255483899891899219544479114020556191002292679725214000565396467519064525707610706434462734070771055137056111812915124446005221945760946536523797201387896962979583585072554044655957213283322372272154679710951458774153647099878501378543683974704801611288518677818099472520128331174044436330255953731631140255585351125267036272400826182585633010640611651688880668583814638595272431051539970032367606332458613622868304902756244168023385068000975044523347706612241095925426875251151348303105157709049112209846153465364645646528151227430138954156829633483278180988923219017601305321042774925969374577752826148615275689500947318413940639453021864155810095370090602194309458104138189030324935335634486639774518759815274126185452511285932299439892194634670280903024358184172290715424761799862476941244352561244879013174110809437545381045268841191696787188928973728920728944756132628408398065861739636130204242372405225130531355947555219104047058286253015316524442921280040883307472540711510784854862205729368024417929124364805762276626950948619038972786149331587050980244540973904536087732753549514742722296446732543220066182820795234619469043482253970718617962051371129075888077425457093612661648928555219677138729996173533077684727675039358394082022860806368065811229274097571216273636698303921300029242225780628827113673858395705781360438258466643388881566449086350188099029465732517965668795238170741941079164206735630080003266464871852908328816807674421582026503045048089333147788272700804539361113378403878394467711695143403747382179441396061345335431983368576126891592695989146441909733358124741098027662688808715774831574695391031143440834113487956769455900767863965070060132965713246106498185040393863236054374268043787348122961633020734696157931165008323950233149796007803712098461665170237493789542308566385818259622099450897802743483825337891291321896627985714960798213166689496124350831372545578542766115882264147727218360891893481014383372355527651106432673837930830358087960129359981878503947459191309968890254346861199532547668946359071505916093902284765400999314300970140100885792451383042255133274919578341613117194415509719122204146049499558237720975108416749641615307772989962699812367998373864253875780212510343470091881159113632005790293965656169264990422319373323204688539022859214002018323540505864781293313338542620358718988587009855417716852278763550085112205497406627551626105935456166581899565175923067276778118519814137413242729002307718109535393734696530014171906883115485052007920578541975557936914730986752128375313570612088037311657300643621242791645113287707949106300403279966791379042490221857691466379419971467277756610467011994213544319791351627572395896253727577526100200936539306144510639176593127123583808522232004704)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [14317906064598445457302235729657074926240242176,38483164279603247912460729683938130049168691733781780347389623719737430470004908374037414656520467708068422785539,425749463946942461525204626952041485892102209644524776645149308563778494578505847307319775586525355244917319834440395088406487216637162116650509807927794180,247184888024242910679602475615782379328177886829171981657102402892640378980630918658300422,85508105368150102447628187303475393256964313160199,38483127556750916523082353786443293724196752485533897122051889262763551220216452511086272043176527749725494745608,5986529308893001942756713143163825739201733915760833820943425162191336173788133293791355136623555690143495284858051361707911353323128895643928295501178289101321,102317425452138002376975518778592140233540389444110,167497575985475619003102206428257196567,249905167909731594173447424219434097176,30181453675467800454776167274781209,562241281978999010048667499556556543172036732764685633624048453168694455513788656558583238029553301232157,282480259840127418054408643319870986785,154206026214182859140728755763786553893,2911754666534079754208972741159,26960931164773413913671621050810905182412361387062026459257339713196346077016813442272320942484603289212065551599102278597468208010089717629036001746141674724590557005072144943,20991059113793155282220712556070328624411353266818495681055662519185084213504365896288249161345646985896315778856493984619057,3179240392720226253803887204918,233962301564954213651421284744607832631,330332467688374718072334730655377562168,65541145379474985716182625965558016463884907682110673700342796443166837278565553535557684171533218500339043179067,103856217867581424522463737713902342651320371877544287969548861,10691527065739337662724047892049519300285565471582461368894,171958756270280441658137310548001424490898225981960815650221778285701372315111857868867733040619672212069721708010473173226199615,1644411893807714120905638920900926028061249,3836114778784994564571212357823830638083545666,309095714281007814508863939430509996571670733531035139856522917195325005696903503344923802846188391815979742821915224,2024938600387604498784555976519630067214900942131839017229559982013140048706201189951042525785,2024938600387604498784556070895899853984235690896615768221488258780556895671880812959885990490,82372746416715879092079915665150630293524808973276269106423441333270488472116268775164311039763910217329606957659,289788985546274739647263435732494719581,309095864679479776728939814848195186460739878533670506799484605940362280967091562354363089253783159561780726296517215,3228691499240032483407235750498,348932491227475346269392866984326142564,289791501119667565757524818067067640422,50420795537760240583933042384109827473622100230594404563622503,81921771140855517656613373013589794209501567818674485532215085862639727537577379682761965937692985257990655089257,233962301564954213651403263748223277679,40242806535669791162333526314457712,329669314647975300667681436734557002354,30506011840789780032247877854730975,312791155337426097103823639703425329621864166467703052136407903576660553924462808618549048973194084822731032350530358,212686783750385253642010752775200611129,289791906777763158809924318839562705723,5538024652475905724783647090723664490941350117159697155200100083555431291437702233212223081738054615388818442465145822013,36348613611995264138558119378983743,2177945404801116462586411520497713007827777,3723877189607836898926196857667,272548373140418531757619997148698376046205124020770293741290808949394557087085538916997958,27423036036831769076487460338375496,356243407552692432836389369606797597514,25513157709174282682218376104739414928141933905928956340706126,30506011840789780536624645155887952,3487737931245402867161138792035510608657347480282504141676672395455716174956588573444625516517485790134301821282807012425785020902418383607780473639682164497238,7405826668990339655455143555888901741899178205972399233880,4605887303120431452157747891942897495423571141681757863224969707515851023633743498388224549646106484481497945,1017796326450663813898155357799849828476367701811501916,27586176753566502289896292148353887,37881900628680596800355847173487625983921856231820828651614549219689175335111178081095540340549596903507975740258,35040001483211851171140664895392037521464438567324887563109759245869588695741360223902668397090328050523628729176315430476645,17122293773355483574641838759321599632489461353622895036448872351959066644521349477478509272931174,25962742157029449979516414812232551,6344161390467620807184679080621971260729127333176245460421778541709253328416115929302268636953603359926540164081409181903364086209855921956986133354,4624255451664775872053669096530562580238729079315396195060237417813234658001537683055535898872594647076051819,85175122133508940499292995526119079468504206339053162094402415,304683695435537670540368794,304684876171286770165947306,125340695066782667434179772166104547542600479290837791470722846524740898579788119583529907,157122042294923402086674237212369892426055585012661,281811183622982011441178835392545430454,13484440866232171591421192708834056213101223695719496514961144763430622240175352905707520791452599,12163081962518817783158759987986129997195563074266295966650,289786876145964189709578563828674337725,11449101955737750210540516575704708273457645322642947511752094574118788041590154913013940820387244445173072675600210985299166624551312334,340170184007416542582401890240292527427346333935354460633088562276037082323924,3460278737126403354460035144714900351178799494295251492757905096085555576256078571956054381196273487623404691395183641467855820761743757624373478253666098060266,43484089655637344348855337747683542650656240278507,163139021021750099800751272405972852025546321193394745033337808283947464385453889582898161,981077103682695465328296762778601955568843997635632077154766143305281265949655148953276909368367630097407]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 26856266887208001398633246943722695777220837997457349853657019761640063703757831444494524327192896097096564650336944338297332112171056649819726640302277756485569761719514118070179025072998978843100524850760732739063844350020904767547821386352433719743885026283548655801237168110844691924919272316857907434464962473232057301125594913240499216506748968754989476938743603272723229793273192970981325405915359801950545080933089653903742331619149199716481961408497896010236268408198147658557804393690773308516425901112973442849235712745726483280747135814533459782728623021290634261874135233139028948377340061593201595804601013846411037469099592746540793440569469381091638360992853367629690335722791990625238382805639489289427218408601178503726952625854424407116686652105355481225253657827985880615829537573341115223474115278733340488109577061471963043843132727449796647761108481002885688869514320041705137589818081324697191812745402973205774128907227895588407121328227546282154368190665003047500136146559261663920943545375741916824204154282455956087712616595283777760663470242290655863232725183242528426198099226132434224418357977786774355347765637655686955437222733781230697560470336464359814994815585854440957865147005852306513013064561034036525146598870136065228511355570947984580354317456783944092704904742247319524152634507154628262432815240987344378057445823726393526868766193409083015435044854739600338919005593703000187410464995781609189636533245639161676137570486528389019848662855124008680171510682242317883884562079779848015424055700658903504865665179987396331595164178892600928290002715359869902530980617875906231575533000098622917426014399459176024102449181984897774038876744126401630988200504191815051911887995568251057910835126240071779944656956268808591341003439397205161883288340334951273622864771982051192340129198359660267961354749274709480652288416180961162841504128010476423043198374482480121337828472565342091310458900324410081173157075276845608197768717925645273727845724109148297342493529298278083243398576458775735607617915814079633074171463149405807998267119454547947510366349429009982673298337499286405416445860815801584216670834168228189937263625207842518708966575522355697051738873703444056690339544094146916633819681850050310467218952898583242600062729892995779585611279677841683526406061095642515188191087055318620536198648285625883137032386684108458582863338905384440163585119431453832221113455960126763004209546891132499752698054167367092468186709908088371114987424746183667301334250017877098384084324890478684448069690269599126696969702909454038220778892834527780370758719154839308849499857807199841571968917365349309676300350466039177896610502747862118991265062622319212290741267822802407480074237909745519355004397254924442492946747148499165525758288008185409208157991339627430323668526353836832077563535693650475883752519634838498681858577022411973743118269034753657601480812992219044009733371898391383743653578274681757118657625646710813746855966060732606330730413955445643291343707805593304015644390801666879560519765063615277419166348128585130102382080584279508406919229835670461222212183710145053474571052338)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [82659457010768049429776797966147566732506259403836442714285990013425075621741702793312463711873499532654802047188185688737440602462976623339176066129116,20991069220407744657375506987702487750805612636820907522571225399893231301620280931181943911447279499134499083107281722776901,30994037522091017821628415673834822,233962301564917945434038917296322026824,6810549741266999499170308890389974628154992785249593603574492613372632925268332373385570707036155083842261510432560959019103595338518613628188761460135600168270,233962301564954213651421275933482196303,304683694318546005832244561,5877887139399834095167569058277644270212371261613808637725921553685869,310328530005202139381004787078320217962549188911963031244552690929066556294000480234876492035330709392082689845927342,94535371519146084451090793492116420813448395111953475880914165001556137794347250736472822420628592770082573270265276825142097258262988692991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9168627324500863264767377374661797862354101426390099247865751985701242840953111179544882591694678443413558870240224255293543543254495310958103063140339237105324635051199391942570699661905840752390390530814830485218982517024654474610582702808859969758510488314304327115810421882486579497056065632300843214877950002177438881514623374816648933573711923822584101142349311448004379908147657353001211535372047811248948044611480662648060395065148609350702900556745057445348219543485540572290899100746731770732955635898876575709553565801516512071945584932635489610215583569248178294962648315733717262069753972582802477103012251858525659764661147429319211841014442424381918747015617264589821353051457683087827137699156397736757410964325546326853931016663065487109250443896480652416787837618960815998129131966288067697395476442996152235033285691867463702142942738918635700363132817923511316661933383706004876866436601131770672084902009949856573639730323882422214743979861442918704927750461483125996956067853917431523150620317199733200575392407677141876016501809445990517964546112735815462785050212057942182812456651590611382901435857575880291249082227041740866735871309045030329416614871630800292936650248609462620364089791874406354579922195729239563481019286783707922381033498842622200162017679478517098689281166558736717830641683871048843355276352917577116803168241047258099496526721208389953975418859036275695283319761208448422534721745941048245323141528950646073290521283665857011274971383239737830493579497773177445712450380121453951074090100115614809254025069683633632004332596483229915552506168299761441095222575203223829402312775551674756280386754223100795452363731510872125414053943580692646849264756916478523744464202493290159603979214965860792568862242619674565003774731776123542613203760535324408091917160869937872371221262442851553351604331980554671321794732679665015435085967715200813160711068074083315205939398554983900152680637020107853172896326828993475269962112431903045825963142813785200678192683578866784265934350636433533269866854441125550553892251027078055445808888382617814046877326046316205480360616040993625126986526130754968733889130342299178233841641657733239749106982860519237730077437834735602423158081255713098284049129350522959089140821641197829494776152121910615877449122315474570985155713403432550787110984083199557417128884797492358945454919613932973542909327991218890495416525124155219907902379144272156973379442525473343106205804427068584997748376663412570843003941649467105420865242162572485276346423574101410961240095272979149339529739118456038104519210438358208478980081532886745488761317777491999321680796339328163393578427829313856236773097263516730251924280252058056963696877675885593850529121071034008782994243018093628924)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38182532481019269939383645747308951963016518920740946858640869201950209969369444189270549400197079722174722449110,40891804031323239267119471429131991,21624860734603832013989061646740960913635198615203051957171112846406240642225960448308452057452672303658729335342100189516178063011978969,281816538654496022417107622021683224282,281816538773337057115110561200664223451,2902011109721995836075675182593605976268510,26611551472499923282298785941790432,281815158995071367797147947480680505059,14185311605928214596865422587983628588533598695716127319389044558815845195510606379464211636428519,2373971972710176683570887388938277423292136,329668746621658106478640128922217881323,1520674927042515682409854930635960743669192872205721325,289791501119667565757524826864502841070,2592649582828779881006801838577472042843921114556049051483778711104034346037981996783051658055953419622343938147897941743,353595011656118440685056017081438379760,3367464108536527704703445376759,4277160454942871058207024365313672657273563276723532301362561003112884371742054822426053354554757480506909668638337048313,34401432941222511394496344577285883,9101164750077662493711942538084517813428027452528681671717338157137030331985502809310445078417271895020576508,291120647708517916223070978167664254717,312791155337426099838387708386443503690637211946916274650558048348759115710895193447672014947928569287965521821671169,41979616403328617031126449122228122438261277545874919123412224320335776991863345329132632872513429088939083063172715010694914,312791155594327070807907727379662616998562581837199411392513019983139414873632950485485678553944560144436939347566339,25962752060549764136460023461879556,2923872924840597328651607569360796778831621,2592649582828926664918225203154215135381220448120260031643085481095953551723702759847121321083669900809742986191837437704,289791906470754029510015992413751484170,343897182870323434220625242545475628786480183076899840211546761751731577386743271141627924780499722833754651629936379768099413771,281811183622982011441178769421579329292,38182514101673915628322293912937597618362772654517996551106785812639647460493349284869831604716369935366730391309,2562385147831327950350006079982947882309901857281577734380402323845705850366134638259559848215995499325672964351290613518,8238815992433418513743719405319116564704112533710523112357034505465865619499934397243195003637590121947176756,312791155337426107494566240265455580275293139998404635429627070670886387989822456485440844542912040776520252184960821,200602340649638467309850074452056441200032125427513,24345929805390784561056781399037630259338169851757444656733549592301950769459897343802,2971915259447117255988376635633689825522790424814124827092764387226590645028953915,68632968991577027593831481879462468648930265230064161702941809117392341540089916207024178810327965500,25962742157029449907472015451135805,28559851265248772635984466669248318,562242102431693292499725084465685729421811128590328502672876683565125026599143027068483089772896274128703,150928744856492619251123649671364043837138634103158573894536973147080427734988138114644078607094030146,4416015825037921780944661925077989312310648643,181244044937473800445988390233830422494896011616068,12677760970163748110652309704244770722722909933247838625605,265862475864986437616253342092771204935,281816538773349146078086672142931599176,2341302875456925339103330191569326300405578,397747368002151592428150604,84176372058397339682805705941507680146060553493581143011422122634173947437955823011022887598188467166968661450573,37159741609703309695206128017841999,2592649582828926696275472847283988236847873224502287959234935391602635011490895280415890038868302577111003126807981563728,1113240908675622265489826859800351249070671192160373942728470253306466916073776407731803074560470517555031,14317775400160234294262381622154342858139017056,84326678703056124238682607446963779617169093439210325408857172568387075842227146559780490869785648117719430078305,153391671408081267932334692188938656351793310545233408670925388876444058806997353681534538436986806118,233962301564954217783582029248094805868,3179176318177092119632185827195,9927157976533834862330577492031000552636291600170158928927816804830035987395121225997901593704522108998524797,2253121445824357722827531111478176186255596979832894065564507031725717802967259510638765711235,30506011840787271275027462660726660,721436679079414528412521768036006981406662039132610440,278527483632198672159912751880686927942552624451826996126672101406341605282164252650774423,26043871829302539998677888865181603,217312732224333817671950958465282146108717114754470544870969123827830917271840629676980663154375938418899290955970420878635802583,3238212052651303958905111156680290321478795508190140595666691344867657168899296674256452950287104279122037692337341177845,3381816807492636592911451318851079699653055733741540616756792898939327432207537064979108000252871251973143376830866588095854556357877058497505271475965119058065861568995327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2269799759323039350873130306033005957381051678777065766446119110616898571401544828766660963525409797975460428288716146048795743891703795615060837708725167190511213131041477175592599774144709871914900439128940482683938102215630230959608987571051924993987139649548619176968291080942120856457842186830196553511518340613933887972898840644648257859857448233221275869128329003335964392354233697729434530031200957884039159006587592154552495414115307482298609461107975745222442375794402553748652653496446899635104093603095808096220227565471212085836620494081409378397838703520785375264087234395621650350056419081559969870021035350270801602056852942014027208309837322145827547903124385160722123178486751388070279253726004626357821447904103086773555656544372351783360365424259695502703470323513488798872674953273660574367696480107739366738824750469167118312564820944869959080233506981327512862015269855456147979211800552255887307155222048324316409381320254520960471648148004030152433761075981928213761011702445874626318973643027556246746524838647438690269372391968600132921495380824696801543943299651035288374443919872842120406053578532967694480873244708718456576998279280816572560799394589911467581917883839761527758490119349849127616086516075015768364656492887369098986832187391263855700369764840869142793675570347316147657139242308526468051388999681352383050816989872193571709103915018302776765051421796435422824813135653892834317721099393554173373719709285016051866321649330226593588249016324274109833338074032018072716945888727403963779148386977203415263883455600322674247071058724364778731407071189837799779991125374924095833420898825024983459866573995032256940013987242439556554429013254573049497167483025372643322167289345357046039186176753177576475078530423784398317141159346975242181783591051527480507449367516307575014316319786669311045415439782583660353709228449255198401124419883477406128025083980468755996424027210587644862248789484440866237392419514988140587422111431190435942821514971349304969213536001116314480934813358457876931193187071112933228175327775589858818583682130905603109839737346469751080218557544242240760611986924481918215752584424808950254274364280619632865188099679748928649919327276137022424937005752161136129273941531845708480289977515791403553194271942521031712444916371040845828472748064521561710029190830108362347457050646431520631260224375821620555846296374027936029415846394939752571465955794513151549661711969187199846868979687691706399660026592248489436860868853505437557548931369943238100187720604364264527088650143239527021166329499327616767026897139113770792763755632189140761824729954221485594384743455773446258310736584529547614966606347096194895988419515112739904903361381019248858250647924026927595957801083382749618376478057089387635733897272126311526915069962198235222733197515600876668835560375567328238448898403983046987323501590307994335664089746272481925725177587716690787986653892076574739940394342364609458381061457171075860527314753951389796005332337995793948217739676354562881795931367657561612664091433315181150076932)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [395289557171661395244793236025147318484809356513270438819566469532362269344646848707120233177223000060179006101757983,18724569263683252225702512578500398520581279407530575594066382259014735878711235105218730562199609,1633827695238302482453386668063766522715813691027707299447447919987795923269917796692862476349,1707381164732808207304453654812349827792762579669448590492827696991920836450869561984055874188576932698427991949127767266527132203095112749949070,3238212052350507028420781297789507939114571948905459846891073104280818868003271648561621202928800536689816007677860487546,1780225902381883854858930969703600415951946441584002189302433637266283760593383731925365308902812851142666270050779676707265909465599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12426353613652690685281188223782483152895909467153900862773448364249405213550287543621647087612518222747146263469786713791340711961639566812999529302962608017027296471919332407531698731005350154097224958448636892308206283274994326125533947532283249519374692366888501050436245181868399390415875026003654021355480335938325720509660760203748457705388054572729192347795844256035686204529590198073232883127457759490717387182177533955232197985052580217263236131045829515100465821988205723072272181215831359697272029976104391708849388443290971387870849612211252250724605608696013554153717724162034082773234491449485881892836124717490688042096143944836111430955217145169014849368627609393644155607701293835737226345946955178865921689778402147384859085658112310371906403012642833485884152042626574153090097480954074359085365231027683248028073070014320943123716037995343172324227569647846667071700265617309141155366250849995953711867168479468365394854073224530688827517574415795281393001798827933014461289851466987162394956104058752809078541224716395550203115049221414791339672451339503592491713054479640141899335827080044948365531622962887080477518877574162454691362196234886547773890355566050830976813932555576137049525753758431758306213583183767685921674738813074162402560201168153427277846458647859725480311446223875568314503489528144706397528109623903226541706032807335716709598286249146551373441260209250284658005128132176784281785655052359838030369285247757511004888357234330164258532997365357873096349721114867710423205908965898470742060875839118784711318431790031499655507751331271440509607076242936664933588365891555687926301027993085900014855631753872457721989894585005747227861695890781179237499135174760928961078449172258126867288462868728230880927291027285284233839351076352554178366685954748169167019996019015112214318287871906275655095492006592686226958249598325771938636627914309108716701122677786814501639424420044762377263255836925465515175811165137057586345319110402550436151428915451289032154569997731580743010277853459317176799972133480232423363050950733862276352740341658649570349683730191775925599778580737154183449671035137085017732910581051061161825079832091119336760117790503685300003380261319644877701713582724262702828847557939417291797510170439634388359255017197073647349323239116084547073929703594422635818264712045619363260840601634598894500452487972198084871228839527954331261413624952812845338522133544300412657201823006020276757855087416041602696813565459718506141824121888548660976838532665598106002019595081670625537668233245088608913398943041094221701847362526903434696373053134025796315185087938325307534862803949527650518889376940403352154196057412091338956116343708974980634469836582747984464336587944532771424218054179699064788)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3061199301065730597963746537144081806633935471429079353686970821161631232429046405614246076630270806609805207959034005722541215294354,48253119771931322661717924319475953969794498435499648955815417299620259573614173963085684616416643808027664819091,10293940815258415309843088780109249479007692821722569615389144301604145982181680693423016794009990976191865759,171958756179494520783724739080344020137597236919912273395636243364058447381281693834184078389698591866838275952142939917121594272,173312846941654870925894993532756250021923019998698481653381100500616575211882289625622137773123368974644861506492377304869741473,20991079307323435283614074077713511738422549746251536307238729550503881814158654034403441700034958727501242909391409907868578,173312846961858250054585233017154665515746171324621023708703987481585557074483025175723503774975168789851588444592418626990089123,21156353386432479361071165655782849962955516213795075840536490786306407587688685467269585374910909759416892260125022789673892,2582562669242246015755757593086199732926445109711344876055227302048150632056972065080254060552691675857939641309673399205,2582562669242246015755757526336601876458586576147063625963234839788593705674668220148899173324463886255940377891854984102,35038528731028451527801274988871490240705647129713194553753778450761344883579319729565730226098222837111771862665567678866343,2582562669242246015755757359454466551232148444690919048713338373808097022986506823033729000416130284444344060523208352680,21156353386432479361071165382376509365576348903642084092989202365307049566137587064845607291107248836388061354198409037325225,2562385144524194609876345513474937624488520954521413752659793505586542325956618097669053914201526332327973642955988771754,2582562669242246015755757359454465556342775317346017909955345364926111954508980889945609270366813219339598441843133621163,21156353386435786164141111450902148739950287411240909958453634804030947899565698189221292424439040263065112540465498821862316,20991079307323435283614074077713511739417439119378881208377487543512763799227131560336529819765008044566347655010089982600109,2562387610757402067555719516637301710491024855801896583556076525362194372611677270469935098106342096912501936514150802350,2582562669543299824812788263202617659770517063945367205595366060917850110615042147571498105644946230964308861251385140143,2562387610757255283644296152060558617953725522237685603396769755370275166925956507405865435078625615725102888470211306416,20991059103942202244100303485633258024133007684473124818788987365426429831588999744180829765796277036874933722478453425546161,2562385144524194609875798700769297439791413995929412999057542675296201402123520420009817740559473912750007724187532239794,21156353386435786164141111450968918709161165087454910208471375386568459651376929454023425575611689988454031167121045225317299,26527433132854000816295362663786024581707190450289585314002304046222274738977046374721311632746190694700650653210135205356509,116704193408699726835789706580216395204654669491822653836248949482841815233302352867216148316253616407252372737066629057666659503856397628853031752125955974620955660343723558518094440735858515791001345082369304433556929599061618222893981869055]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2341610165964734644744400923956083700609991606951838408727725292485852451264386303574392537333508079843542372960910663126896941414915242324641507272999622163353457057301746572592637320538751245795798535859770831694520104022742625993210435344862002377771451507526978859174396506275055045912618944338214819534935526598281768037086137467875049748702195185624739259852119866079209195459331162016593400050097813484028310194151453545614867650372420131954724174051644226575214729031641521287905605172743857634629906878502730794985279468387509531043272710086238786976255416758276806830396724390048561811802257589307641080251933590409447448164411236663931411876774154481141413727034060317069982328325115026464635366210441892308989989567708700516322495339081112500569212826329115410503573753277139211435405250150225077872346780424689886019257204362490295013969512573789885214646007123494919089568460987576094910726480633656547909996307873959178932082415870760309788184701229787546074534084708558984484169402526882642125114392595923853567323709813081968318462716264507874488171722103662134094235868257080671861968744490332812029483860051214476032374121168317630544023692961434747461484174552611319549786786377137982163640950003745199482123929355669672740426758315753939018866842794167822688783047810683856955668011890952267027598495074301020200311186829736167364023488757239692262607039239997599948005683800191113161723100185846638068678242033979291518437227649970934275784981744878961936831642742044226447635629671848163603363488263712068468547868843924846105325647476434611619952996674250196370780754920935781383336015908488415624676356090223208305750727615438364692976540622146039538185856696493290335595695292398488621236400284006644278453041583267130815625925924575964396154148693556934368048664254625722009661253087834035750709696887953341628600346391677964230282321181960805199073110047961180504905256626963595448654351336071065622854232375164470841004626562376200683507485902655943931996238041899545982278882886441117676168220428676319310849318962801248775142839395107296593503236062307507508495877979419599222717526937955448631600689425751112990842953095712892139600591607278598124976797977797191714306057732621628703838504169073056073528852310282864990307509760032883287773716725535048965463050942707853297621809133116314460151903913126479608323306435880808312818731812842793093996898657603242596343157649893862918926962887583763140961664413433465071316595029863768013112178582376864855406753647476488414827098403259832391646475841731340489722495315713803453194572841891333698066913072644745234160163482315456957588979079296679462256029077360512887375474399267714409777842995116375229265949320808933866223417275004421411660595210060657330655495167009184571024971968810732105750048889026959907356886388960104413390975953595728640757373735476758450752061812)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11289017191333426169787024855152584715163678124663966848984002019026197570630205617269251037609091468480226549647287681748882754356321115041618306088,5890273409659585285854238808529779537328429984802203241649743533933656594385325953779496005252821418915243156,265864991200709287720865756672201041046,44461527909256959555468289969857687,281815159004974888111431009471082800293,186104252313359596696378314380592456949,94535326036262944450975428019511288017309527450777273758854413433742839430645597178226943355145185914009027221426829414038612556226867864859,335773961831563606185106332380087006211243899484005220535030776281456398985217212341723107033031773949065608071518554997362107676,13364630300459275581077350427249839229243026060363548599582,2562385147830997679821593686560734555761035026461339358126640768960929246065710664489726675593603085135633245230239687971,329669314608361218967845431165408781607,10000216203717714557692062135447972925964546852865537686605529536060869200540114946684335187972991326920418634,6037057321082949862597331345829113101539410144108973233568949219654419658454988981495977192651869462854739417,291097155236839750183870429607280342446149891579019909379573220504033291173864287474941955783133860777557539521379239501666297310,281811183622982011441178789212788631007,312791155337426098744562089062176050846217220029369442825716685147308386637082352547400384831423473571297455880906208,2562385147229770778636960507065579618254569045486308732759135104791394377060964673460874045962544495030459507843023349217,952000886339727600043424768211750960885873936794676986626935998717537751693297776378124017452905948259811,171958756179494519280345527730236184562094519726944232193124728521793727668254030926800020294465958815135674904929944162430723557,2582558970343437615886920046280835053392265554783120967436999217824150369870618585487659504555080483645305667399812163056,3744139313335598856610141791455859565573414020002560902240866824573424978334978993874565087772747397583197810894967833023784820328601128339806086152251423016684354963351039]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2211960854164472180258640560248778059205857212899656952989502492449214984209674407934126388811653609851740712105378975043940624344093874836931625741408577102182687447070907486182601823749384075984903036351952269518519815123778121861843587499042334684767111663159844985725027106431922288319501637110049557978456181926036904173680277667760651584917332926759391596593218028720183527078991237486469655354469845169506101124853349530479760534668004055866908806116710863127187237784244848845570671885936222262120396945268750500657097357426556015875925759917801871443296627683665648471106730516302761781030234019022721799587068432002257629158222097613760610897310083947391308127397673644037026508840793466719189608943171056346115622592979901894551459079357661950680058533235403720847645408221961649561654033047926230153751188532669509109733941020605080207414889788030257479536814553381307142197225489236042635963749395026588023353486906811330536170320391039305472509607842759458927823567631642133032109772730767517746876585481990264545463435710417237747357735634693906994556580457977024887337598764122933449720129600217592597639264684957415413611529797195787070441611228304342906135630464397454227235714425305607723211840048627434798209863300438520565280137398610460963337812820386676085976400513276153501789876568996881809702985040039659467109427387312443506835246329932428900577277672420247058624990883528443797019271264867054104729085621556994479387647320504494838574125684123173637090685240585772658279985009160665535529301110674823607116437190159656800747578891034313165571443686266267941312560895559268418692695170201057284149038826990526182455749066888137727324169883909037226992191088421415256687907107847475474497746243258629020093743533034305404431994708430569209862131908866672458767057156844920563543758066654277635922656337312355672919081734406887203428555794849225486672522221123590479939934633034673628530736255845624324036830868837850085754546670674013575546201822515916997331469475540598427248917591440268370929530958070145615742828631374468670055586610693780235617602188741613812864023632442835236916847264135006163934990784586033709552882884442701413484210825789785331794431537807078915277431730308845085599200887727255757747596165005909069840028182071595016685026140799068892547552760887936390966461152019260967101105385528447572454414448367658662755062836984781536851707803458561918107327952505810636747782367223306076052028281590555233555222463183336521111222081263618624523055694272166083785681521387903990436392501702403522390268664568768343512432290030259275446524138318287516981636883734266883698002656342600573874384239997430391955105191149284411259230465261674338391705450425623591608688306333355673092963876129292317718979112759903259824862676544729859840689405608087127470746181280584210849097967408818212554013181940104564997937269484217485300468084)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2562385144524194587474249716553631194861151571068259724720025902008688211135542181327098043966383311140154372446453081616,116206072753179757030326759218337063277003817152474698229174974527869774883908606010751438738980087321,20991059103942202060589053678007346748302553677605497093765954810169473503345710121267188950188843555547248350783848658871834,5070913132336810586925625681435,2592649582828853272962514455360171804510731829160150990742482234783222479916429230145789911790941689246284097215780726300,2562385147229807481337058044489754664457232911144981041541258896960800950282447601702080760633855593364374080287236269598,2562385147230064353182048932499055076397506744882350256820045744446659560232458937064202670932359435442322414364130387487,312791155337426107494766489050073165595517673283358030940371074219857324187004991636174177642203975828084904880612896,312791155337426107493564955599658105537975016987700765897541489716672018179430732586882866621600080174805779583444513,4714346501600092891179363771938,38182514079275647820648470996570434937232089970793275186887414699862599134765401229582606308323843214665362548260,38182514115112384081389119176282251301773438323247869534514683022039582066276100511950797277001634894996373087783,20991059103942202060589053678007346748302553670191183664973855350146286370293236624412838858282058572146955714718048622585384,173312846941654870925894986812428364722801450218635952889767545776595551182812772552452853551062979705879549150297985866742736425,343897017576061876259868907348628663260180066329281415492226727032635417174175072452830164290039208390623891300185410357508023850,171958756179494519280345527730236184562094519666206176583244980628567230399506383021474441563295257130953167159394754829429614127,38182514079275646752654953036115393739721236886017217885535153521536214161244597318472743418003568203184319079984,20991059103942202060589053678007346748302553677605497093765954810169473503345710121267187620230681024899915311714687332230705,38182514115112384081389119176282251301773438323247869534514683022039582066276100511950797277001634894996373087795,20991059103942202721195056539499687854558741836652438589910716167077516543383192980394281886747362959878716234286018500601397,171958756179494519280345527730236184562094519666206182916729126726515601192417585854447331667000434505022302952660226612500997686,774433390253065493408986428532300734057693622542988072524643720697448874880082787972129392900684812962971613906429865112735992007620963514558008,335773961831563607087038430833487296564247537007994568684492814757460791147501478536485693696280475170330412182473648157954778681,20991059103942202060589053678007346748302553670191184658933169074655902671595974928672680766131559079943360159576385915037242,2562385144524194654675888698701700551316819507773575891938806019653872659766272792318672098411598961705526328302218880571,20991059103942202060589053678007346748302553670191184658933169074655902671595974928672676777717404979464281312893104027706941,2582562669242246015755757359421870990882065218697461639216520358786942948005256069400935480766919029197817958370738546238,40988032450143244389577143393230502332311378214818413281488861736440667204656146167893601719774179612502326378597213051921983,2562385146628543877441391073881320490204894468444989893085580995158796268641219643631047152540189197962631669277888980544,2356941198758872125164690308737006928509638537580637773530061714221698992200632811699842875253889630193552826838766325989149641909825,38182514097194426143966685491822713057225884098274705556637486742839669258565765542509509713954614948823516161602,205433698443596463572145013833794328131027344713340661330492619920682787295727855273569877895173550687022555668729154205561224691435377370691,2562385144524194587474249716553631194861151571068259846061177865558581869091305533285238134280897844633779785697580918340,2562385144524194587474249716553631194861151571068480728904221830750419575945913485119347243405151719544117467576352745030,20991059103942202060589053678007346748302553670192994131304726389470987059806879033449656739834736875677867909953042964915784,25440764036478351065185071602934223155504479616058807483991216268438083717307740073307414077379699510435920329668702848293154830598383178,41979636580850028279462383285567227452189851037748588030321568044506286218073483215488316285534583155204721108597942949881419,2562385144524194587474249716553631194861151571068259724720025902008688211135542181327098530764026885218500325442154767950,11539956782058857283130085893456648797656500675424755700284972083685152779737139525320037378347128802646166285269088924161541114175792719,335774127125828858985875678014674891755893466673413870100166393392650117442512960774863159358821840796703113033549805286684993104,1408686130622419101944590563166094823932678305105560998569942881309222751432756289711918982125664500268939402464998220880537712698961,2562385144524194587474249716553631194861151571068259724720025902008688211135542181329756499957953142885961986567013770834,189066744061000697729679402492205387427636756823388578919611321349052193091540321447812430279941718287712210091819909895195873803106263344723,43962784309696056024889842233895827779783772568695769563158049108181410917057472041232047679815069869331081658230386295154260,21624860733925671131220448248693527591395347541027365412888992243510849003692332283088487779118596884042881676507648855466781876779329109,20991059103942202060589053678007346748302553670191183664973855350146286370293236624412837527188031584884631897082215815816790,2562385144524194587474249716553631194861151571973327281953851905538265808513880630037497920900125172864774038608230327895,200602162134785855818984475857304608685577465374296,3061199301065639798502640844362164231900625534992444412550525363299287685451421049760334913836212766669320526140400233369546730350280,21156353386435786164141111450868773943011346427613274386450117800387101481504331640488217616757282056742949528883923414787900,177150859132319097906957915747836795958936197882298037883130669025166178442473238999029488012315997014081567881414022643510987545971605481278,10000216203717714557692062621144843281363945281863192438524203216254815522836547413256184492853408295553902399,7358112523893231053285164181523115179438231577869903160841800391141287235081956230944307879243301858310203200,2562385144524194587474249716553631194861151571973327281953851905538265808513880630037497920890221652550490996409037334338,20991059103942202317483297210409755872131700242677397458592773460774852984766486085872315187178128124889693941529526971508547,52380593884674572442084247261484801391689680989453136462339691939952003597386001362002097249712888783668038447771756121833176939294489275709581915432772,11539956782058857666458662294276647240804761505313392205191231265380185446505320567514818109415277995831101538835125057862101495969851207,2308629782568754283409138409910422914475855,312791155337426097103790248602738182966449166390168423427737536866294947648381613931287114216784153988914215550822225,19797672125653983542215931757995859,94535326025174296769158053066946558968322084608912755476185710387164255740426264947639076675873009670378461159613756973080257768504997029723,38182514079275647386776104325135574450743305905103001707076044936850267600650262243654112411427783217207874529278,171958756179494523038197155740783631714263023990025867621102646577903417766241567276335345246350378903178777023224455186182416383]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8481168426516867623305070251670538435916655067022777542245524860613238895093286542653179133295742954098927881407112705875398334206698327871703038580894363022619443291704753206814603372650580326880706810084808356975903257839405346304807468492051342566497467997504780096469401631312419169477516870039150988884794557498542181711110485345463018211389640924510401656494210098445438118022628664208001100391279871455225984105385349295819387024439913259683864729018702107812556507687700506156438639164169836233893328572381459628612688322329751013815153679928738784242354512199068666034236840512489979861290578011365836750452243673760516979052949346802088996521948656382294245926301313608770943924298756616665454505722296467408882909436748580347655322800086950227410065425396899876259665894099612504737219834626083399150410797858197378515813854609582065022352424301156365144487198754663705035243165901565005142590179924808387199728101890176095720335352184958833335724030332468340866534556688099052804290168730027434042202471587319167056098908365234960849557482203727066831426944094798688040125902635281396598248795913536567092778532093117558083768470649619580321704014187545239827532687468115242009004233262108803105266210246462060448638928628015831036402113599296663767545914795239444125636496616809989403811083584689130106073083006708313327350148678537230534283726671502032427384392408706217321485187554143169614203738462084258236431688352361938247887918508627725577500371743471355565551052153466584980001312672289408821455406641063105961978009645564027961046012967537913675260173371990184897146949879201085334859959303636915136857418575239255574378540222271329436347990146122040606212288150366583033634071547056362182914356470722971225916051702987626102308780139100543957549646854775607596350987592226755450685532850606286313114893758512147462818249425456019749735919341209443349908392050507659213579214101367135400537803684378265871167385209534711069634012131561713331331331333047988500472931809440262521770047151861946559708984026176140627010013603245294322014938305829773008934994235763284941819527974482482125695847270921571234301170291346941802487672227188872658831407048332303576839887904677917649033824703036786832132820797844529397504840035246989129754751908249648467272817800065831499479282767389577756541441756349068994510117633209570305892272673947200733227032597446330947814527756835471309704904709196668253795931814056856692767620505414526997723025515268009833746666274124436108854587588075230373063552520230902399684351350861773562980211500449930241676553005494257317707871508924278791130562209567895599112980404212829788011061596057521553010036262363966233092903734170726883762797863289682614331709353350541502183342780331398085962909633238187921619099724683609272247702894955060747046388154635954834451703629217358301838409318735039898301375902754767277218433343364426326699004959180661471368284670045519634193946591525896731096198735817726135198230590028184246185833476123154359378513413130440759579693057180287811821300220020514912509365644521847535580707103704695426847880697413142096168863561414366949361780426122465997492060)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20991059103942202519311175417536069265736097145934728015759993546469784062865367368249920263530756368036984318117229161981952,171958756179494523038197155740783631714263023990025869430795752677163567341934032412269635082650760278031494879279606860148221954,171958756179494519280400580659826870797090946986421134854384163540327168647126626315873196955384175024672963599159543542772246532,2562385146628543877438656676711066598633860636844246849758508551902386479548798072561117154782440039013618568434196523013,171958756320729785793059660228600159261859030534671449614347627613464910143741755433859070137766075438639769065056371459483609094,2562385144524194643470602467960945955290050921133616434605940006185494640242578587267014273690332751366903473992649254919,171958756179494523038637523153813866906173921116013857091313597237056470310228310119312758038255971474366406918144367659938064392,2562385144524194641230857792549037381284416545004636185735306911005356293272034259334344237233931650468884119356377769993,160032353497710318263364307843216942699826778700253044043464064373551211920521433233947198525632071883692804518102292555714584655966150699018,312791155337426097103890389298297493789283304064523704052277667632673618776561103481584166208773614007274330224961547,20991059103942202519364932025545278401947012127193586902297333491632258331700034878867896249169162153131413774433854219724812,171958756179494523038637545553448539409001028089931892175153237000964992752603489337733763935038332196933337229630962366031177741,171958756320715009589503853393453323143928639367854121853396975110881753031248473696826173821632833337679203381094559699324479502,312791155337426102025438143642128476731928095355747751213970540174879107603006755387683247792023148433680545454598159,20991059103942202519364932025545278404433810486330545381978131645563661762593897948161267463434573669220413229193650271004688,2750660295324169061868391074855430275809927862107697662668067394378981396822596535491046024249447224237323948264067098947321002567697,171958756179494523038197155740783631714263023990025867620992218636354768745642611182538912839111161159624050838341854798601627666,1408686131614033366359803723988728613201850436858723749360695726294062966158750375650147831343964123092696659529668821935854765320211,49043982134685890439944466881301188133980611580483757622536148263011049076480573438699031744287306995743018161902680880746881481802974951086691990545786501538621468,20991059103942202519311176237888626915758199686522304873525993929877888606898407812888099218280108179527641301371816977213498,20991059121181031443977476315969615226030688877621075357364335858060426609533816713577079004921050129209856567911786733479995,4660951425692828050143567422501901178069251209119018763070806266705354931720002715265629389476870956081326223,20991059103942202519311175964482286317881709139957717232428990195178216448606092511106566073525582645792534373682546206681335,2562385146628543877438656676711066598633860636843694656124287744410251364808585234954829492034823358726920774545649543435,4660951425692828062365783280508817695679925339575287729379616628700972435536845411391917188056891193181710634,312791155337426097103857014500861533133498706627828485155013982599856544048779510764311222127704741112023026891860268,20991059103942202500963187036561714224995141977541021706056470281831967458705381796011183064817704181232385948801540714244469,20991059103942202060589053678007346748302553670192994131304726389470987059806879033449656739753607237263261228257253959772546,9119519460973605974202274629115117949969993489551143063872268619790444003917912563542082128031878385584155094,86383317097998951235527954462161175635308213525478500482689497,4398203415873625484030552524890971256367285834215351549216050360473765882156264989305265633588639940182393641174590859744,2562385144524194668114630124196014310047584027839087609241636127867941434461781866846540191230132076206177947938822662625,126539625082167398904227384348410720933349854026733590619036059323025623323501500528898824624291815194210436790114378880241038593591414467043,171958756179494523038637523154087273246774284404919556828624746398550300244261349853362019991816126453385607554039037390928062951,22717804179437491446963884199127529,38182514128554680323515748942821946297243459451329596836068214536965989173969878834257347256549894329692265228778,20991059103942202207395363642886323314812297268177224300478986904735995473133376914721923853427090134015628130082859323075051,20991059121181031443977476316036381124153735480407838830504605409717326633805725321604815232790532450279033212315738973514220,13787312391903133291221575918331725449480062180770966612892801681662593832257115997475971913762465008822757255452468320031212584499261104791039879679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 164615904801400197858428080198752568710718988722460327938044931765891802793344835750239230436355507018488538097466010862490303872009115629880982914634710046963275269647570000907742135191604549541497402075750680499071299214520157593701516755412017323926386633949979636130456724201577495721435202967235758305092722912369066197411217789584696058850633068392106510664575006466387021943152391729743326141271365623330050279761727282164860759975424381162694549412771389114334060010870912652249487811406353222677771789103956938510774003911435317916273355332973637538668362762410068858872467303140689559657689499902720395352356204781358490449826990301400541575155827276686861314827780004257596135896271783450458315314282603511407068237834210210664859245113568658762799260614325747434526514584088402138174127445370944322886877826967613459054660899303373456667861062122560158201023163905225005692558217201852092410903004809268471480101736722908171637300168053448090294106023974653291482121594473264560886978749553425312942212398821705299462630423330652346479535249660671961103091230025737915496911111691953857379626510729068002945455766770713546272350963075689649392953794991385725498474857576121028466071688233830278546079970527420138316477092792860772964393591099044904640811632259643628848479602666950310517570728971888957195944268174591599555160017085393471707236664901384255769320752355831429070859704594793925054339864545240172243171808962830962095392413761801447708333594365936837267779227376885868206788761746100264716914999039973524532967348406126189934456378770647544243464051668632471036683222781716557303262208859670321485094689793775126379792358372424829711198009403688828866323718463466733160196101443717724736300447278400390268027552019225148988546361812159990283140777679376377074179814388558134739447624219888937774748149805889759295756695856843856537836136482970219342451182188396761822535961710166916556626655491360395826109634307522206656347688503904072806933986991198584046150629856866737550512896152878230193065643264952252596394086954432839979416120405411309095040386460624292019294226381453027112173075073053249048938448180403588049613318002928135748573317376714878601186239133936132723831441930804837087050564856705141685424843121628374002073486671962659526965948175669242863156998469940262876921969876594916586710562724006981608643423664774569883009502013965054440256020003222256279011110974115684367046031774242660507411619287624906666702039181851451118851120356626232431776589329324031009184076696905669486473598953519044661263049349519105660045147198377325350989875790479110116158215510056630440699990620043954656821379555846228248296511553041801966198704776880540450046719506847378186207399883353014277883537565344271206511788729459110574099537894488479711965206023953916171670171227095761726712019733289784766554623589349841859375813672444433853295763281318665200585798322164690053330308409799875383409598751912681597759750118776419225411895940365489365794527351786465758111464444694)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [63885019202877784415610111674900822536066396940385280534305075701346608232900763505519784666079832645233453149070,10691958060745309499330998484715814132063937742781365365648,171958756320728555833273365851351212073042773662339513076471713117166640909300996967370243580221916554552924542099221806070213521,312791155594329311919781899607487954563090204129612848870012790512115850356243893093254960199899290389952953053195154,315254232085266469600399392322777801209002274899841917769006001667268876588679967031446571399006856792019101947112339,2384669249790842451347191293280793031379833272483628978933608027493001626502318375715862139690727715522384422065921671264314843048852,2384667895700221500404040402548545141067708882917382120193820659633218811302065731073125315294238438179135380498612703563170348903317,2582562669242502894328458871559000380298311408741915477483485733201017193147087797530212587256829237306675593411404344214,2582562669242502898808769142409814624779191876998173370504518690169584191929120871931673685948499764786428432821480696727,315254232085266467959961348735518857929625604561625893754128928497359549269352012223981821999474914374384219179821976,2562385146628635624113741300869613900516678908229706378673326253331961407386615513313245888123918364735665375269122845593,21156353386434583802085403598349542887414577123581700616131677598318450425482984866258619648688761472146081192341510520155034,20991059121182234044662329835241843626810239878688254559239380961509008923986551064544146502923816172486788115757962058902428,20991059121181783032739769010463998237847387714932135480514566404599993129734551726206293858621913834641119161091221197269917,38182514079275646619123170715437161812652085281171923296024187569238824786628116654173113880449412314072623459230,22717893406639481161045791279459233,51971345109282871203390417810291333421363858574949562643111511056709816816195467314318117918908404881691493954989346843065066984794154849050141919390635,312791155594315872084196838359604719197343267723164560341742713590951279743788879857400029310559229014805087380417452,2562385144524194641230857792549037380980852292179858722054952384023130948524062510504536387955829504019270776551196699568,4398203412265915449419366870550166538247512923520828048618947222565448447337375168881335202619179256692566235403866909622,291121134793357533458217373533487180727,4277160456446066787427834813193548138112474492075227555656410177814014424465987069245450291004879338187951703167723154360,774433391070814543455190945252173435071315944577983124833877631876625061563808911998541108930170425829247858306838108477044774449195006128401338,315254232085266466592829354312898967217562078820846335098842259473404378591502781739353972075807138264195983149738939,20991059121182835179816853054448006997465193859373259169384344880713356204607835590175439638994554983259713439991326622985148,20991059121181783032739770377161912510157832236384994863602433953411279338252589160532188294411883246108437063612368316115901,3105559985242443337430133268424500480298875991273622760112772440553527784573746603168071477007471147409546783360388712180976842484673,2562385145877010250961146846065938745277935288000501473052880296843518812901583561325191503410609441006551532132385270722,5568651123617507613379839503877162742567901268638359454062438893057415028016069395071576923272051269040102586578451082180,2562385147830997679821593686568884689505694235891468063605369530182610213958154522366555239599000423211741472402440301510,2562385144524194609874431335293882796928416712607283546605903494727548485024131370031853859218582749208388876081284885447,291097155236843444121951379665093437289853492854317640230525547376715208210251116842448071604708908986270224082325499810309843944,312791155594304672538898528256465116599813054355881298240341187365124609276959661666323405307072229607156848865160170,160032353497712349027300430254547935480850896128653771137393464464596057704350645272134466900314809111017945666424828808799747158186777488365,38182514079275646619143541075200506673514769576289754252762798404566182783428367589719026407125825983879265233916,38633489352895443293471838822377629535383190002516037373436259915717763152096802019497642286540640749316505119743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 516471232035875356287556293980701968742271801102667817227785663964964261736078843669968020563422107041489451235751233305353944661937106130951641412930802178810230550143236670848291402557133410973872548237798284908243749370375476777272344649148552907379637256447869876410768160676523873495322877753627392635271366450140231229369040748094330612480128293469463229478801844230143523277048492050714454660411220387658758647682838993957123171581871591034593360596365776340898753598751684800573676889797132973983159043566552806785069098201989696344283220869350095068004933899389568584913515929799990664740788554640411803927271612419052861679890763630172251659350515774077937179619921662647102990789603519175503072371072845313593155000780967484851459945496315610106984509518746646508276257183445373177811340908983528704271085404145389046559809866958008245874040119231074277122808871011545077478310817397267068357110043611446321370796993436867283774558982051736372650240090307707288175984273249115304014560006319623899884381143756070556930125795495451155415349697034853130521701801088311665103558584284152890141655536626315301534538375310731503743210752505389749744625987628008416960186397533870160847019431337502524856387109234071402218901916516200400209301960940411292901301250326905237971807378144986685907427414534536739012337669621651296041763640744169806782651648513592978279887449720542128710362099212009575652614369380010256242588020443446502418411743095153057390970672683571346210607414307194826988865437595865537196293712446202078093825435973910503816442036718159271499851660563408489547187318287694236608809895302940047999803842435855117114425440659915391463368290409440836272227042289633866860728682654354867283803551738420864064570318592529444733337070283393801860648339612661589552061533581385062655792196620596414457697375648146792833569432746133962389827626554489292197062446937979935466266237060246442319322573095761237755797150770359002545196991416117609490745010258931523777526729359550103446902253346150619961771724041580796297189456895415667327022097446593142610779532030946323891505334742335783986779553097662166077019488060392295799099487900625118098386651283472102715474487803628962700929266990190945131887069168015119718433853839330689538107559266263079293679708766937984892179812304024594284453511294557035031983587453856754178760429547223477548466509489768824418821314832766252712158983259219676924492335162835717506650175482883987046882567010415972882394168920554464764801284657074538470541312915737289870924703446998946249301552834122807625958969336711284707172223837906784342521718745156394413076019865398813759847381784549313739095406828855073751923393690989947650587328990980835600829191474190449899407334322120907756565074519750474553473886562870759191286435746469883359654065475454394076100887882446060531853486461717630371311009716507990542899238475942088)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [312791155594304672538898520106331068339294616574778964619091923371603045857104700297893517939174845403177079667796993,19960089889033437212155476648668457,312791155337426097103857014500861229569245881850364804800487000374511796077030680956461944025558291498680221710789938,38182514110632894597033510755167366740636549767004578338908370292922366225726204372421617524450752085820335828275,171958756179494523639424052451395453677989783495094913621873147678941052659219315243798048479545308386574394128997846320163171636,295158683109073492685078976167587134213606527271366031064391999129225971275429993362541122360589656661791353071848223812492569909,126539625082173491939754000611192453748981365988600178181361881668921259248998829669981458249178538602107487690478708972916200604676493782327,34401264526974030852446775298764088,34400779250851853524535127854820665,295158683109094425451992816744922765574394951839978816889232570475404133801754146849659639222733593075953541647382691314327989563,2417939932029701533302725319917509378518511716864374719162155510992662143094451113411459082370440074221817950952522508536260275055933,295158683109073492684601921735953232700907830746813619013361190593088570943858808879369465481101781878142919330842351521427991871,1425324181534419560221221788434288080267242376488840180881004074157067076952751339204219140528517428180128379338472935821311100431685,162272924736836881596125321160711030396055319434247171687276119525258881631939059439269839840820896643040449075484269253192523727843987926343,19807763923185910186584565801606132727994097925800982887073570958684436818686617415700764101744302401439658768042528068326606813391859022,2384667895700080273757768874463437859654742599380630928750823121377232517545099890438434292587881539641025093956529613983143390457168,2562385144524194587474249716553631194861151571973327281953851905538265808513880630037498164259323809784706352924705533266,312791155557608694684392490047130701072103020940832595388635847299898267852727702136915460684128000569733682533870932,312791155337426108041045173486845919168044474636382750512636490702760562164687966634778651284027328588332080983813461,312791155337426102572784862339571051356639217985693740122550244437082180302139760509407264552726230495172703295745366,312791155557608694683724977802117605995465886510089103077797213724914664534629246545347422184771152291157857414524247,312791155557608694683724912611992887990449304675390025078429361391825345266356779916130858241507242722323108842286425,312791155557617654483613516369621027430229308226141398869552980961614958324497150048113092220493551287549804788428122,312791155557626613462582227586463257199351582003253885451541919559754558280901005215597812864275074797522891216891227,562238274509227991959494891989868863596310018437203514922600878916718143696562113381621091274633811635548,3105562016171643459427353584681058638412174449689978811730777918094596525381713752360128768532530660773491215629549495448669943606621,1408686130622419145043691593682334863986139978058465929876959433980137423926264170175951212145175183541341955967814450300722499136862,3105562016171643461891632364288702732476527456476578026146311304179029643288695474295840683257493384567880931180066553623748368510303,2562385145726703525663621919978581222254058167315027696713769313125350132595916548788158029695131288980029464443732733280,2562385144524194643470602467960943468491691784175357609690883372823261658567102158710278443765926114737213914971759553889,312791155337426105306748143926027164162154735240081982796016296388922965672034667148410068228875634906907225857568098,20991059103942202519333575599154789144988683057992801072068754103700658823785310932112462855886305212722845860277252299795811,171958756320715009589246983790394428037217439202340710058379136731183658672504584412663402857373341799741258151705102009283751268,2562385144524194643470602467960945955290050921134389484123256705599032002840394631745276572363600119567588245943202458981,35534320707622490737542886463504920353011937377871398916145057621006206379750931691652290582470982005829831353794113877159272,291097155236843444121951341589432820267181913074234617741643161994166420746848564054448768784151668067077491518244341630768360809,51971345090990259185342529431546431377244489759328623335772906579459948659362898664967459766314886313479559846935288437442349046821664440641054241303915,94535325958626162003629361514714294196672606251527308944926566523280712568138366456972300814060363654153853554307374083731181251017371135341,3039017943512592580622784282402254206183481719843787848291076603977286008868173568447617789040457654029737101131011397460578569137518,171958756320728555231954717993000740491436750040554970353235317642976268573679785228952585963560363535561636232238108987988487535,6344158332953112716107512163572910105169442338656162849864618707089947564645723981918617277103764356517679009151789336333898844587830090286397238645,1408686131779297358554960966115226159886177963622930034859445529371506124147255573138686392565934820344808700313264926543196010425719,780531672905050962900554883599764330678860881023526049262712570660356739755529655271020971803433921088496875499146412903157885572063354939354488,4605833538308896890584828710407692797042383165377391905375332319985986958698403080776042505964720193035611513,7798464258163324783514441793421115872071172055790213136599417448303576427290945314093751441440445990128692605,1707395297929720916567526454407758188811304949836470437398573361755918238338890348581514026593093894902410743126263047875331363288217200422399360,20991059121181031443977476042563274628154198331056487716267332123360754451241501411795545860166524595474749640222515962948993,94535325958626160929302440171941760761128659604975907694038546713494649565610437991427504373148074835754396731695475239314873475859224833422,2562385144524194587474523256450457316140715696816228540216141880347541863630902356392774885423526292916259413331091238287,291121296498029971516866750780102520208,20991059103942202060589053678007346748302553670191184438077285977357861473683787335698961307394035893558184258696127398915473,751348862853106255375576018647930768087079908341296531,19808595726126893565370136763106377980057858426501241926418706764302926622376821857577125697428174817060437379547124648512602456360856985,734164236008957625060172086165288251801881315537188074444832731768428028149651079829145300894008093030611005506563105633655029106720759827669058598803189158,312791155741117701465498837535386826624737851381013935635573578837290483324060283618365206641164186727690754794302975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 791599098541102429011890248747122295045602864872710405392108972936555239613771239891460120186614309959897580247096413118408151665327556141109250080998513311606923245136024180266791237136480316084319172611085074788255609285385187908672434576971553796252633365567567780246978227308061122970791063290196950520324847074468687645774516448295371080774014345579444926511175261058444304919434825432264010279332475191115187622871789119960587997077654279918037076544299053153590285833262840374892654057037963493301599480294425408096434222336532878305031893999189647331196338969107457055516482673762077424449157038227108430861763975663907901774268725546288264775057071235377269667545312626797982455853351903985234383788501025252954001460026228465910900734299582728751475323700807278317131926024363612373411666515326194690965567456124911236211331126831977328016436879071727032153673341215258066956274615204921346952358840171822335805822706396053128984303389781759094783407247386343766686723868040415237726770207826401329597362946252639075340059778693268591353291491846802868612141943009150779911378512943333266426872133148573539921539464718594511976118156978653830093477789948035813454275649821817542523638518937368119348459691575624824423087310563886726191993081727792758244251597319147065480742644378625969503942748009045372552698789196605518380400874292644302022608907575334731447240651390295413199036476463741158443307868689911077703403795450057108245118565272131915050085207478829873063455323705886003814927461966436084702760829598580901091428975001071948481518806630982060407507138578979428696124951981958792822732035692469448929799722547863370460709304393955528379004912109466632069597029165400494589509970505129344128655509764725054076309664994322403424676847575623457221820069403858581629197237141512291364518904948131698123264415277913690242750347857047006474739613235264117296017394752999792236404423062318352671666626566356652534392833712735623383655837283782246059571077733757022245551700972208477559461141060023855106978646943798461031126384776138590244240869426081116401459719154907201453912108945488420021970274996228906579883338422008739473283771215549208755649925717324468793025073583813170527737406254491110104770651382295155887366029687821639512368601388471112672476271723388881240641351292681001300453003647678764902181439267583794688725021776610771601903205229292578615219193791541264611153877923463133911253737843397862770970742259512159940775908972337649131875926298658022028877952976717066953603595274329724735322848332197222960470122893743151178971963615508831741976654189414290784596493838224248678614437838688946083413189671254878914788809447449543712894774888818471337509694358677670306872722328007967534802738563832590978798123358878522683472948644633401147082815817293640234366671567420715962201158595196030539017203617039497281058860397987550760174244871993506250065586895829662090508334844635850091188847541840375665453538404370619093004104589027833494636940680856488722153417393607649640571514162718277215517132463732230664450582822890834406527768757314713163875717641168488075468629050170622107871327290510)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951431707867741022454155227893674949231444333220497654488106948520389823796306371285937347435941844856375,4660951425692827956434939035814079388476150727125531784113310826812609250074351041475505047681173655258246820,4660951429247210675641565740308828669441907408310904887899624115969528457612599182271988023720983617693921128,2562385147680947833096769071077055012082497325456748850116401239615616241570582857742136114646723479400520364495355359101,11539956791536003961282240234415932700420438042469208423368188252157471629234900447956701209011481593841988516569529645153162055102082977,11539956791536003961282240234415932700420438022097853285020026837971783557664727915174670900580048123048737556638668324195224744812982200,20991059121181031443997635932493599652045261279630575402034338469084153391003637758467249118742906265223759845520957201559550,6993491186098711664335718945862199271823977254153368512282965024249583432891115108851981607943978748243226313712435540380631730899894436910705258495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5565806765411670159492214163043615128482643894122896079345933440354499302110580542985608092941981783561572652106783457419594129770447763952447253028876526560132687776403149934192080148795219467296137343686808332122118056228650954994194197325489598718870698595908162904672934992112744242520830610218815187215913535369612304083874362651089440906316283747989720686590322141437795674767994819489038106119590110748736941889671725746469850061470822068742889698390658276623001433574239282454012909695381009847393990551604134304560583663113659969703640630386755386610649789765172403495505373422913091467078102665873999891467139423405137902685142384034277567715059677010297274000809690388830577790287994035716553852687736371826116357850291603570655139609454928704267277015050437497670792215939743736557740262134761734822008787888559425860978353159265639050206829833090679091111893103175340950056069906766914586918502060948858867120239255911696077620547109192860984878702297316859319064567553081828675840056298554023750900975862194453226479854602085044811285244791490276359315546952953755183149588696881468853987179229478855666159002338847656806648183657346846032035138366838353873404380854936830901462540843696557574764517972597865494182681714167566216778963590034963057830938847345576216281623087943544251199604513011958915331251664577871818648150480155515478204191679195345519807673286556858543551886020237673321344383991574194261869668326475874328661749528465218446716073076342931317407395673330076813119543742562239614690627872624140409144200655520654235093463495980826408832743124135998829273519972474384666065217616438995573336022997389396134645258830805003099659657801611376461234698401061128392768023432195192632395373954795660445623134525609811432972429849032338929355695397508184704268566904726830363823971979806827523485521558770612503992151067774598768829520912532583375696260682932521523560171906712919690770666084754142089077709322592975863143158759876273699391247638897636477745430372254407773159428451605968417256514257668062211939670547673426823005577561054826506454751663878865489460267527383997332248334684659520527126236198577991732737993791682693243486609153208719744423228081739904656625018014074931695778976849398936976554620225280768852258694773742463524283708879590068153378955086945640975342570811603702694839299324833736095957989795065441979007539545044543353929525681850250740082558470139092815675656323160877040392473743359974812876541794110956094388521605393065943803863505667067460769527310606194977539733501933045680528743224956068354116473090704568426170486837531177844670273406746778501795561886969750956540791618358812957589258149631791677027469458926956526585908901680461346392833337611612539602429227722123176)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [568963797081644037650749394020273362851092618057315891615394388038648590096966655688360866018655842971723]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 76 s16 12288 (Replay.Compact.unpack 76 12288 35491879719725322448354625284136666620026542092968222011179413078608496809614173069675804328164889210835967873719725345791733752267354719398666565391177094765096267085643131438601904028900934357907518987662437110803587321198020766102504686669116170855229039605531747874173994095018426987491076405790749223927751690797409305192551542210172927606774087768679717481956835145276055214147558252914795066942996193)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985213827285576823883475472773555338942523637768 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12363
  rw [show get s17 12363 = 32566525340634699967247370370985213827285576823883475472773555338942523637768 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985213827285576823883475472773555338942523637768)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b40 : f 40 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985213827285576823883475472773555338942523637768 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985213827285576823883475472773555338942523637768 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=78 ∨ z.val=81 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b40,b48,b49,b56,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have b40 : total t p u 40 = true := by
    have eq : total t p u 40 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact eq.mpr (j15.mpr trivial)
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
