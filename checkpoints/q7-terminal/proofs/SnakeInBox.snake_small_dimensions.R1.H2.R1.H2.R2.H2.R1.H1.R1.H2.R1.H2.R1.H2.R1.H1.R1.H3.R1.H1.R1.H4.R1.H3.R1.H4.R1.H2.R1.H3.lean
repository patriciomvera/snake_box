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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 8246941245443))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (leaf 668530540958528860065840054278))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 673463561658670717739598970888) (leaf 4342033)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 4243733) (leaf 4342037))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (leaf 4276503)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329)) (.fork (leaf 4342041) (leaf 4374809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 29140078338053))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4358439) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 100609005346839)) (.fork (leaf 35738356228151) (leaf 31339772813337)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 772530199529286403885239795752) (.fork (leaf 4374841) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 46734143692805))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4342085))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4243805)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 57731139264581) (leaf 64328745918563))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627415068771)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511223) (leaf 69826975162455)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69826975227999) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889525345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 4505991) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261177481))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 88520417992721) (leaf 88520417976457)))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319631452557349114944307220)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))) (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 101717107876007)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 128104447402149)) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4555179))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 96218744414255)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4522421) (leaf 105015642841255)) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691389111) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 141303955857593) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 102816351084699))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 141300197744829))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 4424133) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023109831)) (.fork (leaf 118211393151111) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 4407759) (leaf 114912858316945))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 119311441764563) (leaf 1158785629363639204299945443412)))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 136903762043093) (leaf 122610379350171))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526567))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4555239) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742)))) (.fork (.fork (.fork (leaf 4407791) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (.fork (leaf 4530727) (leaf 138005152948451)) (.fork (leaf 138005018599603) (leaf 139104933028083))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775308983) (leaf 135805995245751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 141303956283609)) (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4473337)) (.fork (leaf 4497955) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4456961)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 100617058443311))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 11677319179) (leaf 11678081070))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 13690830859) (leaf 13825564750)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13691412556))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 13690830883) (leaf 13825761358)) (.fork (leaf 16643981347) (leaf 16912449571))))) :=
  ⟨⟨⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 112162266251316))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16643981379))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (.fork (leaf 138555109113976) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2629779) (leaf 2695315))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3776659)))) (.fork (.fork (.fork (leaf 3793043) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4137107))) (.fork (.fork (leaf 4169875) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30133305390) (leaf 30938611758)))) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 31072878644)) (.fork (leaf 33891450932) (leaf 18859163712)))) (.fork (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 28925493312))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 31072976960) (leaf 33891549248)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))))) :=
  ⟨⟨⟨(endpointC h 31 0 26 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3580099))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (.fork (leaf 4137027) (leaf 4169795)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22885793868) (leaf 23691100236))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 41 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33891647564)))) (.fork (.fork (.fork (leaf 18859278414) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 34160099406) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 21543698518) (leaf 30133633110))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938939478) (.fork (leaf 18859622520) (leaf 20336017528))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 28925952120))) (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30133911672) (leaf 30939218040))))) :=
  ⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31073435768) (leaf 18859655292)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (leaf 31610339452))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (leaf 668530540958528860065840054278)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 673463561658670717739598970888) (leaf 4342033)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 4243733) (leaf 4342037))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (leaf 4276503)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329)) (.fork (leaf 4342041) (leaf 4374809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 29140078338053))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4358439) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 100609005346839)) (.fork (leaf 35738356228151) (leaf 31339772813337)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 772530199529286403885239795752) (.fork (leaf 4374841) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4342085))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4243805)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 57731139264581) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627415068771)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511223) (leaf 69826975162455)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69826975227999) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 4505991) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))))) (.fork (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 88520417992721) (leaf 88520417976457)))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319631452557349114944307220)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))) (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))))) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 101717107876007)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 128104447402149)) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4555179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 96218744414255)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4522421) (leaf 105015642841255)) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691389111) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 141303955857593) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 141300197744829)))))) (.fork (.fork (.fork (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 4424133) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023109831)) (.fork (leaf 118211393151111) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 4407759) (leaf 114912858316945))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 119311441764563) (leaf 1158785629363639204299945443412)))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 136903762043093) (leaf 122610379350171))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4555239) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742)))) (.fork (.fork (.fork (leaf 4407791) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (.fork (leaf 4530727) (leaf 138005152948451)) (.fork (leaf 138005018599603) (leaf 139104933028083)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775308983) (leaf 135805995245751))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 141303956283609)) (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4473337)) (.fork (leaf 4497955) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4456961)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 100617058443311))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 13690830859) (leaf 13825564750)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13691412556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 13690830883) (leaf 13825761358)) (.fork (leaf 16643981347) (leaf 16912449571))))) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16643981379))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 136353804124246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138552827412566) (.fork (leaf 138555109113976) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2629779) (leaf 2695315))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (leaf 3121299)))))) (.fork (.fork (.fork (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3776659)))) (.fork (.fork (.fork (leaf 3793043) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4137107))) (.fork (.fork (leaf 4169875) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))))) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30133305390) (leaf 30938611758)))) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 31072878644)) (.fork (leaf 33891450932) (leaf 18859163712)))) (.fork (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 28925493312)))))) (.fork (.fork (.fork (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 31072976960) (leaf 33891549248)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (leaf 3580099))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (.fork (leaf 4137027) (leaf 4169795)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22885793868) (leaf 23691100236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33891647564)))) (.fork (.fork (.fork (leaf 18859278414) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 34160099406) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 21543698518) (leaf 30133633110)))))) (.fork (.fork (.fork (.fork (leaf 30938939478) (.fork (leaf 18859622520) (leaf 20336017528))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 28925952120))) (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30133911672) (leaf 30939218040))))) (.fork (.fork (.fork (.fork (leaf 31073435768) (leaf 18859655292)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (leaf 31610339452)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559123,170826000649884076161722269654402371607,2416681423240792168138723168324,244597423605448176702958263867608043590,244597423605448176703030374238472605810,1644360053834124907879560590187592116539526,1911588589766211018007340781751,3644649027684030516660369002680,186104251986542214890497141950568992957,186104251986539797038821883895200616638,43974660955555465882030788471492814,22717804197570936019325552790081802,2795589178279578608743152335584827031729545696354209435921,3763488851832612090560235606405,2341300876828104719811335405163223560130952,19180040270022906191279623248289334568771031434,1022703472242945877219088469046803203202943228927859116310700062206226553326870721464890069388,4536095224758256227553485590925,334986226631124635566015799560618381710,20528264761449158454122476777116054,30845604526702576669080,408123902083641667881623481283866594532919425361850473357914837437,233962301564954213651349218352329396670,138253992091478969425205513262121619927,38483127579147543625771246961090723049620094237470744730461404826103886761865240910206118934124481063725250155001,24502874215652748996693369538679290,3142467069152843407176122764498828357408841358121915657886746849281250686021341695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 637563495495350612463674470394114791484881610505032029557303901602144167081321163843715731003986657086367833142366034741685374050363012533909396594829493614263327672432132820586546048474602075671352556422428356878785202746908909536146967226366785906221516655685154038251441676563693501453720091242969266056593533103816982261264796093069216882438728299702827312757047889759667889902195755654458988305559675981032251578329783099246791579424626914081368388810746691132959233061656616862679063969079697557429205359114583353606118374676203192253493178919011753946561533389700473639646202010444716690029207785366778794415780501211183277546953081026829662278802329733289947650405924661674515219882770295582767826445674313191310571792119099620309922579078705927008997052152637608641435412671586587360754921883663540728746699824828177338528032199273494025033639497514145545473746626945139891491926762327896497134769907799868599527610617556216952693664750201542211838651820471901596551010391252328831426766153903143320711334692013263150634250675874626006207658143162270569490875835002694212443428024141549650327747224523026729571416851961934054321798303397900072328626232349565696683427566063681444634978436915113258099249799541152740149326720897048205898380311658159983767006546283137373711076068889199049066291789245245446477505144508003293873128808868767336954952874923851984449090890880680182693062499368193728770118193984963113621980277305574800503697189879075855191170443187094170601580743328075902759895749641849530998889734421734771950899511663966914371876285307812120902350745589406003516507126902184414087655677763278384004047408370535043592700526725221646759844013216900017362347056085063138515398022386396913743228487969920750289604023986777827917174201444582000940546119424885624639248893238034090818472311368825114817902017776479435540581066203522874247583260860937994966846547088929710881642257439276081885707022065676626911145747735829591224615711167571955868419673794239427544912008162145764883485511046049871002168404556324670055194682194488480268624506736227331276872726373909601136718726558185796095247240533499719813306617920519901035068130007937848620004658731596682366697238066892751350464589803091586277073344433734408244568735082212123878954465733011877999916709373489474398819704432154605604473334634541832649927383390061316721637911586078874509042076199094977773353844283258039605048264870574607135953303690542926823129008095579657497626753097928144356282304486078925506931718986877716125905381505070049097936010386937975264037476383048519934835697693560881090063291188301469508511919381862901989597005334163042529868048327886176542306093963317444848647026246709397713282791020858779335927196383237861910196206542889812901304094873565267211014092763568676620408972007902881115037993341988322130211282122631359108856171294542740521696475217866356841141568849635355421578344247067653897285961846507663656806)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715716399240931661029344854877540980,3169205089899514502266808701557,34400878286054996355003299541553784,334986226631124635566015735788138664569,140940972666,145237709435,3644650234838908657026756776574,2439314167801031911181859215795346656301697,281815159004971260743622292214492959363,3644650234838908665822849798791,147387617928,42269670743487100654289191162679948,29856974738307892383682901658997389,139865002641,146311647892,281811264772426257750606996552715342486,1287211731688800043706501192404475069912759643485246107,74902377116,2991094064391856910206391095966,3169281252668872079474821173972,34401264525765547754731697400451841,43162096766047774152942870219264774,186104251986539797038821883895201075975,2308641084901010426155525582032168899842824,751328401830199965595201289394025873053751355124290313,34887626399937359663897861271524106,43242750948432238402841872903017228,285803329997958015855437189731939980051,29856945013239396743135804331037468,285803329829594543882776625237187826461,212690516010896621932307325074059301667,265862395022569459364472591800288678693,2003742094175831478059072098554501804757799,22717804197572706780649241734026024,25962752089568706389893164498195242,20743072342043673864695520837386038360581077006278401755315121955776693568483891057067994224441392945898673142204532210635564,20742921026024948468895036334026201224358491486610492092880829319293776829771931231066870428601302154042567332525089008751406,34887794776707811614253449079100210,244597423595537402833829644264231375667,25962752089563983807211123655054133,3961659608259324773984574608185,42594189297145527381072347183256379,281815565128544398711162796566763541309,35374632025900666463176820036080447,7413149764880913888520984637866714156560603212235074739210683026560358493758442177649163242043670164504941376,244591987919657472650655796081387279169,7413149764880913888520984212878239447203552837648250742975533149257783987295700315301312212741456211000529730,83725451844425820941511342822903809514116600580225837215225472111166850208939540091494242187384200983880338084675,44542568424457712653901311507501893,41945152189828673927506035142103878,38133366589275718217158620500136776,334986226591504507170974256626002563913,32453915510860388548708134814192458,34400779250852148744550678072136524,200727545010068633427437175704557556558,13470597561009151245349360354816754610335748943,82522998042045618328831928757347668956100251115184777441423339133742359188080860568440828300211199407927987376977,2911758290802529200292499755858,1383005856507937219655295756560047774142849795557299030,2674044785497858175912212894551,904031575804392245143645056591249485087655456158094169,244597423595537402833757533893366813531,82522998042045618328831928757347668956100251115184778044025105730863712516316645196376804246037322076475300615005,20742931116633374997440643212921619520878246677775658240199455666736943329459597921056556931382682558308162073870007091172193,265862475865002157194043504385235358565,380176407275923842260080016913644009504578146004177766,281815158995077412869076046160164295527,42837340469862738669863241236419437,82372691316748093803254367658827688787963892863198673716606169037221917025623974151392268368555894653258804859762,82973918217938195109594074691605759066972067595719203603507235525934162536053313912918975312142395441234980213619,44461359499843887198057040104985461,45110396607160740651623352146137975,45110475893359959425771834543510393,45434994447018386152554990564086650,138791064443,138790015868,138790278013,138790802302,138791850879,41944676733798531495709248820712320,41944914447302065171209562179834753,139867362178,139863954308,139866313605,42269195287456958222492404841288582,145236661128,145238627209,145238758282,145239806859,81320544239665415716152514691791528398083901650143717667621206156317868167222181045387414413038197831975636669324,81320544239665416517159880351466065799699587081287746414529302681975487382372629568720531217279518274300497990541,43893452030941640426186517068977038,146312434576,44218049870799285927118155486925713,140939400082,42593713841115384949275560861864851,142013141908,142014452629,42918232394773811676058716882441110,143087670167,143085310872,143086883737,143085048730,143084983196,143085179805,143086752670,43242988661935772078342186262139807,144159773600,144159052705,144160101282,144160363427,147385389988,147384996773,147384341416,147387093929,148457952170,148458738603,148459918252,83124224943235719635171635790125739235108425847705307328324405622454604698510200329967535243797700195904162730927,44867086978116139380684467528078256,149531694001,149532218290,149533660084,150607008693,150605435830,150606222263,84326678745615922247851049855681879793124775312746367102126538599879095719368879853020949130970701771856513438648,84326678745615923048858415515356417194740460743890395849034635125536714934519328376354065935212022214181374759865,42269848960903835281478738002482106,43243404621879115461828206064210875,44217594224227918884573400583508924,44542112777886345611356556604085181,44866631331544772338139712624661438,45191149885203199064922868645237695,43893095480028267547037878207058880,44542132587345121000604190248211393,44866651141003547727387346268787650,44785739406633699313910045381366723,43812342201985809133755960339600324,19148456740462739700920832449975237,45110416416619516040888584421905350,19148456740462739700920826275926983,164843419934070030979772996301038031816,45435014256477161523720047385777097,45110495702818734796936891365200842,45110515512277215038283743703012299,37192095212952838640588,25963197756440607443559670334100429,7413149764880913888520984637866714156671071598641041945514151242586982497698074120434302128880360608153834446,65237724666427198124510358630496312898308342356962600046829561139376293444787952315900112252226901902921941750735,37159692081219635016118158491751376,29857420399139886651724736125899729,29856945022911245715650438127719378,32291636424574613711617968346076115,3169281252668908119266956415956,3169281252668872081673844429781,4437086614293784211702045217750,4437010451524426632295009489879,3723878398533908730527935632344,3723878398533872701730916668377,5070913132336882679712627823578,3723869935610413541557664486363,3763492480381300689683561190364,3723878398533908756920510714845,3644650234838872628229737812958,216680227991626147812073671582868935647,29856974740725743914825768683082720,2753282622960706511864854680545,2733473164185317259833700914146,4991683760158784831759117456355,4991683760158820860556136420324,3248480404358026903089242706917,3248480404358026903088705836006,3446574989898129970780940669927,5031297842006212819711761978344,4991675297235325671585865274345,4991683760158820886948710454250,4991683760158820886948711502827,215350837716757361802056450171237143532,4120135278462438794664872776685,4833217762395335503453115126766,4892646137836059539611007259631,3090043418600422826864725464048,4437086614293820240499064181745,4437086614293820249297305211890,4437086614293820249295157203955,3169281252668908119269104423924,3644650234838908665829293298677,3644650234838908665829292250102,3248480404358026903089244673015,3248461060364195340917863093240,3248480403177309174984658392057,28559851264043388645279596993844218,41216362206317068411627154429088763,29856826167367962444069992995918844,25962603507745050016945417319617533,3644649025913053013600563106814,36348613544294680262278551577203711]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 46524891913144399606639249395698803058079851892764732388670397720955201592535966161266274197342113809218596986520081936733546198630379654290170111760028493308903513774887579065104956002484580114051929472693852108879029991057372839055909041619765751345872565775061208384953318960645104124196202746896666976401130534093362285711913259502931378878470675185117218643829764490971797441749799628464770942462935139269267288714585323128139282157616777861545760690013184744970531689670235436167117204431895052068166995517924413831486326226831185455459362102881636484611413047146905776709077034144169145605800825149398387882093661395998409802943643216526097051164960422522201274461139227249711495631573701572750812509401636800700577127722081085806725526110752992030217921832538262553861510826145099254440771348521777452596480229667489132645454474657345754905039817627793137413120242104268211405400971654579965804868333426375227234415435558082821307074912664013377919675320738641912554223255663914852082026275999162691200717863682324032960469856013420961811715006190392932066610380470267690562230467678898922855468036921295883387174878346587709319783781272969742151085010078284550923110392936199135499985789636242127131552328959032912969543885771728284055747872982283056865504247956029043706541719664193787627985504372263812347011007616267688649436146438580130685541781326221393674871021029550525703212823923121335607165596578363054033572982607422942189323383118286800921870770288810612961050040134549854080102053778625382715250068882758201280948690422397828697730644773722583281227763404429870274690928262599477029617920384728431824436178914340895581140534218217276716222230975696931804506018430573280362751707436161640590515961939015694393115121942069492592632661296562094338033791868264796714092598799089999741983256518185981667134397936099291984780981779565165597918751857288532818078708713853062398081858028346963653647286916915395992232752255250525606078685841991171743110829661117450521223496272528030713223994999900601554195641756664989873325986150907147366464109403825284040889040349348964010693894074365649395690459494558357346794318973803297926153354585900536860587323671458567352059321428768078564247807581780633466376256312513213083622952102219641624321119261041170578651496489399355535598994532021553046359661320830863413613350043151741583284804592409100719925936693926181726146653237225998148218980796886684176176080747055097599891824147590822943667055137102089090976226391030091218503144077191756632388383629782645313918459254245784579754193764362403463513191761465376450100667235348607948434644979448282981475799643846193427685807873853214899046119359905344266110790455195302922973427280826191031271624553843623591254097158813349027859043771792345053144441752986985553826662193210236399767156238410511753996462913535895007525082284032270445082460332298021842337173954340139830024858246849429152454244199284513537793189465928165212305461069680270268585936676924827083099172820198219913740735859908869644511443248526184899866167700697247131528200302682760043083238805189563608618957803691259950924583097099402776602394342811957376056302321146795878987656738683896562682106642463651191238916375684749640093220788125173542738034387693757571604417616827469212735822852197047805682788203373535513416685066190330504316582557558820433993942586267265572167446450895856199634493733712421187845721053777908478864722778929145361543338832175079588785561557879924638227215387751081691275472597448749427394335371081022751815219839458265475730277968495592846630977486319302157079029330357944110932547917652979725236468492862132467343719561842180676284297436920736133564778030472626440831402801260314006895792593907590869597204445259530071893308405572759200261237870286570189394017817940788931375484976356432514175378627832920233696867290643461720702870535761283327718940148237152)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169272794910591342927906903040,29856964829951874714095794441851905,34401264525766285732600836907078658,2532096083573410033867266017157526367965099561926928337424669274927829646793219470841883511909864749414718467788333224968,40891873363220765035519318435795977,30506011848043777960030395153749003,35374939035030261663501614721930253,2341300877963929563555027906908830953804814,1341088527779806517131733431260576619854252772232008725,163707095676245912167820605346989001079831575925784,36347989610424589072672802137445401,354247131342993247830427383323773178907,265862395022569459364706811967606887455,305740289611161949215212099532488086562,163707095806914341065460975316924850280854010991655,2341280274929994897358997897899396608463912,10544838510015920506478571170457858477467634376103020467243,233962301564954213651349218352329397292,372204367015233805325378681560091399214,10544838505996790878585371873455051089480949450164382471215,10293784026564443633770880109336166966934176673919234338953097325959867440399873894197552372887153399201633329,41216391921715633288841700593538099,281816538684205374434173162794622653494,37159860451945310204367207345001528,10147000115141079057027787572036833402723196514612464347033891640239104376330210866481071185488105355262137403,285803329859305104825625751834766808124,1341090720299871455868478214488672755377476238050759742,233962301564951795799655930503409701952,233962301564954213651331188558778078273,32453905642403350847595833979311170,372203474559489802933572223882201470020,4991680133381362016668612301894,265862476172013705378482625205320029255,285800814810803691075644055784470811722,29856974723799896564089489206973516,5031294214637899650934769095758,37484250253795169763518807280129104,305741587804222453913786439643521487953,7413149764880913888520984212878243970332038670312134476217135051129184505654476316885845004053331520107156562,285803329839493228493781202322612229203,36348613616830967308897256181634133,36348613616830967416983647238526039,46826839702944776074259020208796829101930893521090981702463574285910283355,36348613544294680244259755021210716,37322139518890043049210806425490527,25962752021863252519134941309998177,36348613544294532688325962169226339,337644682622688423272516633379289797732,36348613611995263976402144514282598,3248480403915305045320213468264,40891873363216485354801648857945193,156864157617870762744337563727712851050,5358087406120805716087221326956,19148842992262549350840910433326189,99062617198,446096283949101959950210161,52093929536524157817973,244591987919657471765212080543328801910,81323296491759298834499465447642746447057114078039772697155609909869516474457649534521157350089456462022934893687,19148843016445345784024781799429242,29856974723800044570458016686969979,26449272401930184010181749831210108,2505891692298831159309897929854,28559851264039846780347651235779712,446104400660633770826765443,343615741612568149783125404800753407109,82372691316748093803274738018712480107316412808793122845778447401112254333827557987151930530444601689587186766987,79197344908,3971604240612295381216374363278,249905249059174629048298761330619094161,337644682622696886934710375181049500818,25962128096455789640779783964759188,285803329829580036330057194135986017430,36347989618887069809970807240135832,30505982130228099601562316544185500,40891873368057206489989958640243872,5538237673179725129625123463517238302173248512725373814998622593453113132620068445449454538130053176171178006813884912809,36348583901434321181318742463747243,29856945013239396436858044321010860,25962752096817538851017280993006766,200727545634048443732645679314963469488,29856964834787577560138378168931505,25962752096817538850997489246409907,281815159094115033863545688613008446645,29856945013238510993142506262533302,35374384433056663080426609337603256,30506011845625926320801133582128314,22717804237470210811408947867817147,107069113233770075964654000251119853755270839671903934306423999,3723877189608053087101741962433,2532094851809576004460025538774807685994447709289667701387214202753858832373514426016863041025920317547642318160429946051,29856974738307892383735682780533957,10544838494668413763817148472316243839324755123876230599882,29856964829951874786206165037913291,305742967166545125882749791263095395533,16415090826825700055800632573809323406120719566,11280538132163766671033091220603819863560642821651993859281,3723878398533908730527935534292,353584951580955029456525739244800513238,186104251956814728986137381747525162199,22717804197571231167230731606037721,305741506674584039602324779197553579227,200728924837970407902619165202551575773,29856974740725743986883362989511902,25962742176372263093350481607529695,29856974740725743986942745207379168,36348613611995264102518327780742369,41216391921714895004714603023602914,354245183993957794326849152608494523620,24502874167286566609022247913329894,372202663164052316589805480618274985192,289791906767859638938543304787067802858,25962742176372263093370273354126571,212690516010915964745421141548668556525,37321971167507476194809173950993647,1341088528850547207576482719799430839476078809672062194,82372691316748093803282890141689376553011056102334611009695253804996726167374876952974116303354357207980226745588,212690516010925636152086164764332397813,212690515951494842859830994535776785654,289791500574969112473224703885473125624,281816538684202956582497904731738084601,10691527065739337668168565762784531091430911583823256098043,281811994919364948582176132473665361149,265862476172014913714006429475520648447,34401432877147376757435356195067137,354245183993957793293813470082250151171,233962301564917944991317048532981880095,455767690506018993347859746,978837084900182208182761331370631377005726971240666352743645687335313062513457599805881743160894183019813,167502038204720104756529083238304879911,284702823599019958592428866030723548750091206965210887545755374890,281816538674303064078745417750848738604,7798457532367245829138306975247496375347513965703340884704827904298015701501669669691376396107315481124377902,162184233775764140360870569237741704496,25962752021863400039028937999553853,25962752021862366931282220647486782,30506011840789780320504644432991551,29856964820279730161315023364265285,233962301555033768375573541551139198281,29856964820279139865504664390112586,244588255807733968366455883928969975115,4437082995780556760637812774221,4660955911744899023380671066282832814991174862243610228856811232882397038803750733221055942852198883561412085,186104252313359598467265745456709965302,244588255886965756624855137115016959479,35537218124944732582975341588059642,36347989616469661018706706166715899,9099700504092325482052824534226785208189621758,29857420400348812579478538015905279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1720133020657535532010008565193092989808729268110015965722536022811833982074683868124804102746256820176881517354006069317478845524696765398037075179112639135796275419603964430883525366965203439392881340743205545836423796854177059667575219769875621916111620333836605167456014509488331605714911156636634069212966165007981040624832969667777306163504007060986556818730770617521076921224058692260637751493281491505762245480140282171970956967714061581652637575563904252414028663897720910902551963124373005449746627526309893558714193699424025054784202457839188781393873743384587240637299902497600008028295711847563117294903120321557098271807156801732858513645916852537558773377877389513569268126032922389771255733947610836986261450904021859839021396695013821195652730027196578613660271977645578400362119635381192833674132104250185431209052968351593438964587725239602399775988624260571812039984205166405107618939287724074054410176960836983053573022153360291440817818763610235760404050807833790643685635179553764278267136139623453780327602164851623136099258350733865695123270956974447545521645775005348269546461572126604765211031900740276834841074935507102218300887914739346836009792551187574721391439934703110332055280338377178637632580934521456078571314632482978837848435817697202572988850832572657568934406161099377812358387140288391877587902667446681194613308493065580718304224938398902267227819069028106472819776392737573029431975547348683709942149626258566369867047450710363272599399071598308797224444502440234023198572639410996098494681873767348680786694266823405736554389193614517018974102472737151734918491761277070788924287898781985518459615546558255370270313219579359862999569431905600483646895290921244965392367654065852913726267977945142913031013193380348072425987352210987988663153946070885413975626741816794485347929836016209740429993057167882413634361220412227993277059078455202702900928862787589129440667508887175814531057660962153292260831363435460849598586249860115192910714039465152236672069558316115210073824895521975213684266661876751293820231640816915183454038324990620002823646290243578674110869433495973328961592369892046531089587994959542454351589824190859801726685127233774453871284242163945991847560508943748064723569782197489625610677967414878394191846866116160496982980029430923642924317975153968126396859887152801470899135185485696625060730902049963785558280689927189012672675910422105563455162968161786560652155597732012269716750359513795786481915775624622069161706110574648465317443066020432007740291760751091102667486846813982489119701096884056564211005411028014951138428663891279823505927289794755855240562161369654973470095732220306059537350500931546049972425952507261567429489274126969973788066458252757794031592520642793654338157105325543469369693425269450716202911061105971565399167379985240418428779162853504155436669022087946438612998955299040505883177526337197181269303030635895150188927365853342894858683887496740863178512852523414895534508065112941200019422184350244920978748239456304212720754485401381729691205352065163201212769959035156305848794329114204544873533202214231196311004964257618137947201850285931999702087212477627381452622634998477806520235878865464374182038829472204715676937741834029073642981534660741433619172874256522191313612007620322408289623695944456669768284057522727149056513299822456503116109955532575036454426011155860445933763931953197710703792085616830040860767060706266943596411358685347642100906)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011845625926320768148233295410,40891804034951787901631408023180851,3723874771756359746468746925620,30506011840789485172573072236779061,157130338172143902267518732275659071711016882804280,233962301564954213651331188547771995709,28559851261621995177147189905331776,26286993318060046896767398479763009,233962301564954213651349202946281674308,904040344814216246511890287541567807235314452946589253,134472424053356799471116692638978624781721787176526,34887487749443295939750941810955855,25962603507745050016945417319388753,3644646608061341673967591003731,34888101777375073651259213396514392,20743072342043673864695520837386038360581077028516815600138193185157057574973345857957073822270729119783920491436660962203225,265862475835275876673440246468148991579,289792231296310772607553017854593472092,212690516010925636151978058582066206301,30505942510100885079679265815664222,2341300879343272075559443289259857728181856,35374939035030261663501588951111293,244591987909763624186083874248580306558,2003795266946496588839308881118231628912260,8478221252284022627814164079157133880512645271896473948580664635230758524223127240651227401393802,25962762000337853134059480454010507,35537218121317955232211248051066509,351586728002387962581041538487933834895,324351753498975302830003808327808685712,30505942506474107620828778805761683,82973918217938195109622594687851264783086572197651643407595114571897199853101825600898712412067785935227428378261,373681720590049961508890890608449808064944913542545301766644130443234175321141426436847700846562652650012295361109320521415235224,305741587804222453913786512211288921755,36348613616830967290882857672152733,679722338041349694338028316053237445894361838196484750634406001153676276646330730607466959224539231759985140027201183,233962301564954213651421278147269629607,186104251956814728838563429157848749736,566442021587270072026644404795463514642016541684069690739586125042376356709930427809005044384787505104227697510422192,265862476172035466043487901105787508403,60669120550673362361612728829531975455426396494750276110096052,4536115777825355249546074101429,54455112777958980425398,484814970777868088527394488,19148456740462739592814643741038265,21905774882800077508576728058009274,23853123972658047144816119916893883,3644650234838854561045811730108,4437086614293694133112160032445,3644646608061449760358647895742,4437010451524300507314308257472,3644649027684030463883810870977,3644646608061449813135206028994,5159836853209985630387390551747,3723877189607836879129082042052,32453915507237153225034192329905861,5506654725619777226352996062918,5437272044353652465894066198215,5476886125610784634690838173384,32453905642403350847595833983243977,5546266388730122256313482352330,5506652307472990087516710377163,5467009204911340248280034842317,5397655544949697129464526444238,5516497788721093635854842369743,5358043881839388128300522247889,5437269626206829298261298419410,5476883707463961467058070394579,5159816296010221388152397010644,4991680133381109777699910096598,281815159094115033715935707226313070295,305742966998171982208312261200453179096,29856974740725743968868964479964889,29856974740725743986883362721011419,3723877189607998975727633209052,34401432943640363051731204000978653,281816538684205374286563181407927277278,29856964820279730161315023095764703,19983776327666737325172204517606521071232882401,35374988619123491063346348387079906,2003795266946496588842850655980383863052003,265862476172011286936547585587996530404,16415090826825700055792172306987554621704672997,163707095806951563424863613256323665909027014186728,11280538132163766671033091220603794473461703446645128140521,45615444407965083192003282544976783211052845891423987363331390814189931356303600575162999081404001916812692543998749365606122,1287211731689061386545984753071077159515751818330380011,163707363317855402327695093332853109212567240611564,1287211731688832716795413882423629771671471279035389677,4287249834010363127072424196001962812927462282581181605195985983611835203796973705267001527966731375974168676970730198766,119486948840354273459809732832555989471113120308772119399098954681451340788032064824139315604504024815,116206072753179755573250979491879557423083366162432300744460298771836411289233000939304045838969444080,55635704398676391728881,43893452080509369971880380652951282,44461359499843887198057044671305459,45110396607160740651623356712457972,5546251880586926886283386459893,233962301416365140424501237562383046390,676054403464321915237441829042133698288708710745259534621733827177980320540537824145992441907717409579247548412040951,13069576964273974769410437655799813804353867091960876078840,212690516010896621932307325074059073273,25962752096817538832985289760184059,388070205934956382462777086,101212264191,29856905399157844589200009757988609,30506011840789337598651277476894467,186104251986503528821133269484504782597,838184349303914515473806082220227423812028689044084488,281815159450642974103518793608595773193,69296006240501402973677720268029883725613507713965441192857138540420909768061552617952810093602229138591064364822,41948588736767976602444545603507992,194750936535881156862761511874672274102826211317532,186104252313341461628114156462893438750,20562811661017478348625540043866176168556402475,26611719862571953575491619640317741,69453588498713201440311460796454861276959200829681003259871329561600760709122188555408318874987370286,289786876145961771415217476801295685425,69296006215863390056605539138818561656835472336468929773904141561741195695827489616119753036891489942019208484667,2510123466684642972023163642691021133256513,8478221252282747677243083452413939059057268632413109633847109792177784402682651727939506324739906,8458985135139518374086571148928912164584164203359723678601365835403828711103413814631803225535925818845402948,8458985135139518374086571148928912164584164203359723678601365835403828711103413814631803225535925818845402988,1032590958712449509734070318427689629188811575299691630489999238373399273430221391357293094342894444189559,567673334280934280540663578191673219790321112100910707673377543064790700042417962532477308824013514604781114407098338,516949945348652443864768543760702224061562087721931005851690818571223658880714942249710681975195744140452733834617531082632746483134226654641526996958993369143133181951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2356365783361588139052715112022777254617096562135940671850921603668670155091326621008838647608297472079067658900151272098110133492732712754515712628739872624381711496364236091929095381777344794418951530335227879152611714787188453357328366245367355618278184324256816552605526327765187648346183825040967511195657530551517146716404208433831607998988279120983958848034547312737211664451530421671561687333498992647424560426164570117457305823625800551928892806903963905733239155311559549417819401463223861000263963562899683174318339516573986703841097501003801367250789522449497961671310770932919777397306350794112812553486853209344384721921230350446620384445301963796411889677995144008059388099725425906272483219105651248457840338963413123936690058039479687353216626944419493203498384910347701658059690045394296276042210281826524087458622430113945335254837891140532925963269990296321026791427824838072104809420566813012052750584761079960871400321661148659898330468946635346572244248770555157651649827180090801730037847239834610736157800365862221152012693481983726906359681223549729520570242443129077181764597683768615647021141154585178430473355361757915121306949096399742088956305205242593592512316692955533832683967357481598869045519670234787734516971098550700620662466765935551751983778802739915422185844046251814113488443148247012103496827474611120715563009652071108356873998694874050473323433692876688666467175826586638338947500383278095204666632464258369406540456303442559434545665752100110053957868007400463574706118342963081441283781487886833292113745625323463659116892280510853665584378089534989996562943233053242209413944562404224197301495660300960521216769863579538569273460674009166838802260836882443106535587496108584248693971034636137081921489255482780073705146127570340548413709492512087061262984258566697848201685229101027595202196828359913510064171175201174325617716266977987794950650856018301869232952277717747821637650232090764554231660573463553730035255919932010572427542327142804408514114742818731107444185295881155119089406351064697616835599396107902411901067093015788383886770967459291352400343860196813912377497681543733817315659743923314388284793754449769328892878459835762025509294113030258111205821468906049306029399182091255865968721944725976062392980315351114148839050761990859462441947895714323419510042714964987031648410513366086737230799412833882483353083265414051099660042186915177623142631894708925424574959007405181378838086553840016080535297906760117313605083509221792936117979210654570645624086145129482608842891367535324952619221209912103660785779046583226377072480613928552365292500386271530695216397638670877614070551381341550308399199366015465217005107611900816992549615743417430629924180554876696860556259355891409073534097160967215610147911791856744583671389771614139236560606999977835917342343671745854929132938397155448221155032199212297511308142365825025856166766590119116847379023262052621381704802807356788180916079359933786700336241277354694269339034888505886943176182937436385256078528118449966434669989077064109092600351380869498946441944935365019040435272831247473173342469929692337563577338909036958438568390760117299993842939782456045274391928672772611474721989246313865068495651074913113179265495167997113784326532316340070555121190655267388225211772608966348872679948224491987389744376778977134764117056304946552617031698226)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [186104251986504738042100789293032380647,568964344695320390775147441914427266067686022329160702011767261885856096402382254764873941928068526479592,568964344695320390772961865300116381056571841703320056926886473789830695797289056210612268837911442594025,69453655358321942773476107320278165878481451844493852089231906923540043075003560527354941676237986026,69453588498713201076061043504130660479560093300271208264420047239324600474407361729363765399010777323,69145754588286522704603626556815290911669751805898623892171830366498028622880777152938649965036660720546732939500,566442021587270072027044926809130401296298643475324742673612064757938953095530505744157102835946972367397477102491885,566442021587270072027044926812114340714757363328257036162492989798541690000314592048799886697305929349472677355690223,69453588551686084321779143767196125746530107433815609771980252278938342336899308212988225418533378288,69453588551689068261197602487049058040018988358856212508885036365242985120760667169970300618786576625,568963796981425948650177770969311506896022615509019744763198833225100842324726990637102669485233884207346,568963797148393639486410257516390926192185705857764403118420963944742730396508208253504325944262233528563,568963797148393647444432031823883449187246029406615409096592904693278855780671988006826474183035468224756,2562258202162231006438951140008716277059688429276030383338955269962110110258640578388880410794179220944608102912845584523674458888437,60127351070435002675533789165768871843744375435078894665534508247351864765070167499790049076173721473598894479606,8440643871188158483114616363511064199287581395979106541106150060645536291534022059992807395277429900113451255,76360477407054610804166178309790335954932961603409772568051861781793419397694410428800794929863925384658211150072,60127351070435002675533789165768871843744375435064084320804354072032335447567732200847639844987915960042253293817,38182550829014212799489637609670129941668581934855805147550854996873191587620616073509148814712525191173994813690,312791155502564727900130119214351414932511506204046042016145253900127186677168738947847815699245134686797519384582395,566442021623999646053985363266096188635810792041791912660587444463707069321476131006363443741857414338102320542357756,84176427118041242914259452935578480729460694330070274449584461678884173661945686701087512052844692313826973030653,2551166169543123662108580828999705350533357425939673229797005513369158702305002565833044383358449531010683511740768476791447404779774,625545331550394435723267652237843016421816757531131754818496164999755478701038149939242788542016315926782271283108095,566442021587267832282302749010390399454525728094755825757729859349509070765200366844131026420826345957042072626239744,566442021587270072027044922735058448627326470938433365854855742655002165763658004471876204127184372840724064735697153,568904646974549206467363467945605714287599509244022265853481071130773965363172413318658338375694137101634033212823810,566442021587270072027044926811617017478347576686101642395814267709998938764732966429905887841261710417401100539894019,2356941198924378206984666498334487211992794857852832237472714990830798611164046729062604550129357770219246121026431504052761569368324,13069576964274287034289060568319288050555597470766064572677,69296061313584868383607670466708413735080614073718194997156575995851958898259149882870560442184106294596465694982,568904646974549206466862809309953721306454848772310157124211158963283571208310534363042369998626767896031314395109639,281815159004974887521045105129060309257,4437010450491282843585693620491,676028851320965334109709029574879854759592719099188855022648718087639191438073056876507818366199286444623801211787532,8458985133772386481519728660810195544772707273568245705154462200624468093437799234490782103583152142236621084,212690516010925636151815924593944467741,1595471651057511637145781069908116348316134054427728158,1524566037222671689324767420516091495029032,29856974723800044570458016686971286,1032590958879335739024786017826460515525046098000388868034959962830412669547779365768435641839444497111447,69296061313584868383607670466708413735080614073718194997352747397704205686885724226931949629477801923635358833056,50912255703847536770046511069659248889598275157496019808523669864792037795,567673334280898441343812354719532915594287762376694801494791827292135326046280444055139189206001691803285641058425261,194765655289047048917713679357084663038287770917294,14011813057120950923446053109443715347414180064756149980166692301976867127092908213547021930833690851619882801899546976965509399547162484268557507071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 167793924814095610425374849238406969519081078791705149079068148243296871169488807247770514938173450834062337328540632118044825731956745013065897470765143099230067816064624650770572702698942102430314720758263033921985145007172651217077241804572073677505740170905569455103906222298094958743325528137476240126048054644282640308086890045559812934367765271909286851729881930994582639440247785330691311152970860300073265296053846831795607843315523877875576350973273995018682594870217904946840752212602090764761623266537007862984842728850891257949954932277698495789141315990092120141808297434285364123690596310263840811310014220304125055123911374420001479641434980447557738211456796081462159396484138379698379293226939072586949896438844740562419454569563176977039705941430287719343379051291863295546785762210015981144055123577645412560872296801603231181182818911092476160750872698556354303461598779478565169429923799108832253387826002164698347374277908295292660265419376599306654075060185082048313849442501351757673622663674467475260384575787772325760054174331729342683226090834140470699127570672877936787273465332945972859193637471196932429435252490006462908371258124676898682759053306329321402066329235578038918559263196650842896126972591511324220268207335881959440647452654253040216776450662973525692113621872207334975059753029673390206577833202290032154925976392529689112423331561003921133925954698027256872256741358545598131098104479036266425472733089882600172075251419677282951085657559186430595267296438361867336674282268103666680647031167813075673230995413642935966931879261203918326828606799252904405395352495053179255620367360044004485394051434174451863443158827613317551905627562618332503704368981571089217381627090439908146661925638884766614500771476385094834525751492521051489835880739621289587123745830592750628444011827217008906796185523583231955058286265851757828438026459273589936590845800861505735022055469409453547661315952350987440464413565423235624581838734969657273337217085393827853865325878693950152355819325030133955394436327051819521762283309135938824976604282507899303902534298085867039739724414800376289213967002961505838209567608313679544671363913066731800017632207076226086059725836710188555671697532183893442737560552380762195471030436004569683061504274533921043520344076886044912066460171594535332469442392827718831815879790069203080753222453762008283137321078097900169893057123529775957994099706628181011974415208523220671225553518498721794282021457888657982496364259138528988580847482550264792280649813510019281468224162160175569834358069789896443454480712019043723088973747427740116148016910180283616284923977943743529736106250533439373483076181397099488307753691233491861331610128753553126255754664457390200982030844711592418405815281990651329911131395895144522938608387378687515410190979795698569461950409494573101520766530102198267962922539616554466771105049834382017963673061255533975158709628624637951217372)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962742118342052648240021454494374,218000531509276575307131956041401604775,20447105414891166189249900288088745,186104251986525289929022537142123076266,156867321842132405853503949265734343340,20991059115024467975846839666937993247430204287036080617903183715497882128016323095228360108397660108721608623531705254386350,20991059115024467975873718244282170485215836873779572287456667476341771092344450283767880418316571439598121571085847307066031,20991059115024467975873718244482419269833422194004105572410062987085774641315386480950415569049904538890056622650500002716336,20988876850167180456767904595557246798569603901959910060624157288170487051602607463370699847958320251654265394103726058106579058369338033,312791456391235156869758768892779348517924304129297348458314968927452506250826529774117157884630684409948265527745202,20991079307321330934404747317531446773276773023868282460265809715668861789639329076462714920994595102075400587749410216188595,2539937398570936700435125599204065181900667498234516708890587854319013011078194283440163642673708165440775056507604677334436088486580,20991059113793155282236390769265573253885255362782474791002514037665726763241821173243240363054319634501515551845836791061173,20991059115024467975873717970875829887339346327216793897753996807195592230692895730546554617072446539676131168146700179184310,20991059115024467975873718244449044472397157973966683358156803921960080143872229228615424336569952350195842110372528584235703,2562385145877010250961147246563507980448575737067071366363928451275299850595823631130336243669757801139998957327528073913,30587973412387928988779165713177276,446097317110909466358946494,29938936276056856999527197572897475,20991059115024467975844598281323858746579599129652718291633614000278080191264727065513948365114892285845763644217427392305860,1643333277851200350167818181110087466559919368892455622,218001829662727834746910491611632868039,312791155337426107220993074574234675957671142225202805488493854332950337296706808055360768130539015015162724174895817,625545331550394435723434526228505296620036577404470122634337219915326570172984536652934959503605452492033104917142218,568904646974549206467363467945605714287599509244022241170108997049362392904039815539256366070047757494641296211548875,281815158995071367797147947480680504012,20991059115024467975873717970441916777958241891490670353978572752350098113385526429430795946116512252277156326602136885500621,190364379786527528689797573576860951731489330010830,36347989615260735199092076455140052,30506001937269170889504483959413466,36347989616469513300632329734068956,157130338308266154443240226799142852143397593160416,204715715834702797636837746145348459233,3179183572912907672899575454438,26043871829302538359198280382487272,47371563053654512605929,13732465152881297704364014811889153839608921599601142274794,348932653486757012514218377358037031666,281815158995067740428888890052562918131,164843095365997562055793276340720114421,343615416985061271416071563395457948407,44541984052677983956524303715146498,1287211732179677796200997457330072331385400454232152835,122767824927528791346368486173232421519142874455111938053737610591066270286831128708974585370038606599,42062268573251263856954838944773913466202794539607579895282079743168052836555763384738789457546980026083704820611419889310474,30587597048392841823832122020240144,44461359549411616743750903688960790,2416733410593332912086616513303,25963197755236404044468907309570840,3644649027684030463883810872089,3723878398533656487157964774171,84415795537784845691319311970782190364,3105685216098421743311342524671906123628092428693868890874303049796452437867226892293684910923810365720298589936107246751973015395101,21156343299518893084113608095392382004052085756922240253431957972804362265486854198515504174966417634184797968360821177293598,287035627364585074915748105188505739938412253025301344490620567233140776570092287731476285995903121902956732507744625279568550688,2562385144524194670354101893946330025218989581404447996972043749996495595239352521365178352266984469800694065672503794466,102317425452138002376975518778592140233540389444389,980554908393378670689491458856,216672439516622947743785463664003357481,282480259840127418054408643319870987056,154206026214182859140728755763786554161,2911754666534079754208972741426,43893452080510107841643329035017011,877157786054998457443349579475537218708819046928726010706394422070,774433763484816993064535980205294452790218393676287821331457194955459535814528283764764757293774891912679580615539530160501640720625459857038136,189999762744103641826122243552342881194195961355066,28559851377683301132772476497959739,1916619174420104935158142454934804745952060,11539956792213751653849026235391686729053066381402085429052057182615841138201562776029419957304775642276095838251933784369736048200227646,289791501119667565757524818067067640640,40891873363220765035519320851716929,312791155337426097103823639703425329621864166467703052136407928096589207734083051955040237095069586177260264276204451,289791906777763158809924318839562705829,36348613611995264138558119378983847,3487737931245402867161138792035510608657347480282504141676672395455716174956588573444625516517485790134301824275962365674029679512829905595314104176123721128877,233962301564917944548541147577282632623,25962752060549764190503218990455729,28502225811452361162832354720013255841776448674739,40891804034950016725963358684748724,233962301555048275485426931488470637494,233962301555014424086594065402703125431,2532113323003378155070898983481634692902850614105542565382209857051654428603030840509053224963512321494893374086920117176,2341300876746955265890076960502016124558266,134471621324560886053047330692977217708696526035900,92085219433704869015626294052713216567998227422151,568964071288979773997581221478470242037603851966349745908950318589294872303310350853754256492674555157493,244591987771101040273813890228576230390,405319139170309633579975374489250866642265692956504714608573291329801975536639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 130564016234712616069993423051604863121517601448773062078097738625186455560459625329289542828087375961832664035903853954537642346269123931682223764833788800673637863796849976197914432434856981124967929205448856199737298110121241106676728858180602654795664856276648277463542588841089582405227436251970467590549626887997903786773004136674875463588839503602622303485982823182226786697684723650000357945023080865753871377972450398681548054388772850113469226360885614612569201906236960208748962027547250995008302648803569365067754328213539642279289118779075515267754151552039668299073320227766720985749417166910532827421445514432566617010282776744427265557428530947959000764462343608443753843630094136165400212831660148236715956864528607009544564780564883176465830238431125551158357148434693189056108003608630920167228048682397533260225656712673818056027602150483024466222709627275072453342664348947849795506758522565071950826907492824422516742191791746205942412196212505638071846871062814128779034512310343733697550165611627907095006188677037820470197963694918182748957826424446017079861490894640740150369088329673698527702885701038842296917641013337217084801096522099114266811594455374321421359503718319421333598565491524335531418639250619135114138366300359417228071342580355059323221850490642295329536725126817037685082212488401855205643195528270097249136124467518885750056182119471940461709486091599861793368148531912577427614876259653846210302426823935630677143170245978949468524232195825586323583331298010518051615040478903962667699653302011493400081829253259447212567295368711772548117880732331765682892604548015425074317213614415606321233778785006343726231361077749436772420043672575786592540032978305043049272108287910677132789367387293275003769555626486321945474768334164100126317020186165331999592131212145160245107835139643937842109487292917520592684894019499414504458041791114937426308664261372934345599499495932497851327070810571749485727931748438751069571548036907964513331693459178005499067355635713370803780916034843345026377130504610528510173995205863764871616123808618797762783058459951904582338278330380334125884540296334339510418439613196690575559047259689175529493654689261860683411970083290399491052427946000206649127299528894724151982429562578364800334453864581125950918646623862335210328289015106506567592969569401352852605543868413172073793519184093831852964360995795785108175463176253580170697581407591816220166041872960417607604893217122271160353449724450999664255646144137701936520994528726811504770812247054489979983239460964489192715403599813102398265088994451216406300658203740732448198290653954350076793253961813821027374258098433372590869738586886877907770058212475222270488507830178730803194248684435475223642848101213055299730350122601920806806031274907703911758421199343677109227472615124650955448006956050128901698909927360239056363949216994364293416936315216320490449227575878704434295815018889234199190222651764291220951419880526643838385266375271291172630671959552272427342167597294835508629863170843462583566353291873061817935609105395053444950652020001125081943707911861045669636831945422409324327632953128339361386972604608370090169661396847950153499335284229100)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1287211731421191101324133714706046450190619342676433920,25962742157029449979516414812232705,40891804034950016707948960175266818,25963197756447100751516811624717398,281811183622982011441178835392545430617,244591987919674398055266631612733234267,289786876145964189709578563828674337884,5159884004269096271241328598109,16414992837470811285772379234982570520812624990,233962301564954213651421275933482196063,5877887139399834095167569058277644270212371261613808637725921553685610,492563259969003541917972800845978598084662040942640539570508017704835135732457818111096993251836011050043253985483883,7339764534965210287540745747774520487854809157653183292490977969085330726116867268976642698672666898681928813,38182532481019269939383645747308951963016518920740946858640872195105563217614102799682071387730710258616279080183,233962301555033768375591555938642795768,281816538654496022417107622021683223801,29856964820278696837386727805328635,1922029796976808777469407530100312333360387,45699771003083432579712957995070133042490030312461553935028580650601669204766175242696330099010730416421207121174833207024900,112943515266043902275985158137393886062554796120358682556241945886820648176156286607051124104295017470686722983910722388938212321804067568559179121663245,6344158337046804726882012482439584832275088789595685636336146918175473405294084794942654363261626057799257159040230929556213452457970283694113529108,252563705030939839641123597313348869399,5578585327524521151566922361832449484858387812249675091987682632888136993940074859832651470929744215811696292190956395800,244587769029901061841402551646400453914,2373971972710176683570887388938277423291675,289791501119667565757524826864502840606,67492325512293086137684199745934297421198382425150960063686985869024032963630769110750403990337663813897737575713,2417939932029701533302725063029983166498227372619155771311978696915669454092696139474522756048017461294999824824639182189122530942242,233962301564954213651331188545892687139,34401432941222511394496344577285413,4991675297235325671585865571623,233962301535226727746971428355734248746,312791155337426099838387708386443503690637211946916274650558048351752271064143438106282426469916102918501963378302251,29856974740725743986936139547647277,233962301555033768375591555947501165870,128622135510503925443984883532584399527670472023345,25962752060549764136460023461879090,7963589436819726333558393387511756945594280072871411138528999162521520195896966835437025421324333744505593140,134472424053346829530912235396271729664673727683896,233962301535207383162880075824964312377,3169263123504034410500541160762,2592649582828926664918225203154215135381220448120260031643085481095956544879056008091779931495191888343373522633394068795,22343301027437484486177898550607842811317216689362592677409484295750391091178791836995,233962301555014424824553915727936789828,343897182870323431665355843876733825740923514682409321880771116572444809049924104095126568204463920674258657086228209494428589455,67492380610014564464588549368374202898056089876156605336649547931567469155597704942351828798718299559706832772551,281811183622982011441178769421579328968,312791155337426105306915017913208485262341846310876479054969632682725234522935024432631590666939781080414211327237577,38182514101673915628322293912937597618362772654517996551106788805795000708738007895281353592250000471808287022538,346278497435313939672508409063586045387,2874765256281948949407918106289586020097484,2562385147831327950350006079982947882309901857281577734380402323845708843521487886504218458627517486859303500792847244749,109644320578830719800133472810526693327023857869752663435182986952606552291634873169633506307900284368,13384316476908046850602230567691246744021540581907636452553874431090532292118503526671433192283601,4991680133380803528527202459090,45191318283739038639238790670097875,309095864624435809945178098569535484973492505831644446657776098912626672911294287526564167349250240966602766984256980,3479275611749555806009808925782865945187950037,107074924672382841248675162690233555042119705486791691966160343,425749259185229842182756200199647291095867612338971018580267266187845439699931628669711822042325807243491998400968546071044806368779344242555521609133825496,11264984700143901770438689947989626683164294455438664784566362455274528217,112496354532402129203304231190930091179697918961329848215576026,838185080054733182254655439126806719823937616631504347,41216391921714895419078755432701404,2902226445225170931660717053682197175836128,4529336991393704444677134131840875239733842588718742664354982741377954525264269260326178651754705546202461056465656454652,107065974539230926292608431557185653223439378902869561890151935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2078851940869033811243455222429077250641508577406918912965514120668899128439872758910581704458093495388893994857125355482769407740351871987430752952305018667494435296292312701193834612679870737714648160031030255608906794401470554170081840427825779272890482676382556778761848882575784774299143385121055056235621170912862983891324611627034478874586440761093387832744794558171776547091420086071004657015189705679062532727397662125538613609672252332011380535676675181394097135736934727379335790239572061960306376254275934994000008912660750045231761104511262735205748680026796776009853564248131240419177236734305596856293890310317846689670119741090008132931860452601448826926111406202778479512194655781033168231430143177573623903307458641072304766191813114693847823646334440115548599866003231285889778725106250853846594715284867662835860975541441062053055738098288374936726178861217962891739886057050216535755583756339533904742811731488486772552270170888879954908266957398180157701552228755569360188098171268618999774562857826827882218454267283671494946255399443743276409330680513765535431803335112535653495676443462767312749091037523583942377881327239932419825283712583956983109186752426979875894314412443891260819666037583203528319190911831279621068360573244119314257962456358198219177635273939604079582464069391310251260447975697528321769464303468980950527038138023393556331539165013969286758456826655235196508906794687511348640536306670931235227950280107524724085590499956458024349465818507396799923572503439040235352969792549389864523452086042982662597704401171533199754501342700311962041824597109029897315037676169670800411436204544414523638132106368041054863575861586985025242085162826875519151607882165013597806376042366209492372209548835094088298723707602129477350520089540661954653391841243924008837378701258700051435928768206839079043370595026434882317809348138994897357876969810388739895089544355524198416365884417736770817382831162749336822213955535537839137832073879605881111169849527628461676850901825591881443543991918680984327213901182793932404834555601926201982515694086578780947190372222845682679580746408663769612164702218764454206927237333831185291748279742665426283280639138141123040179873881433009187767811965722437122605065241742031287977300680812754314594659188827206973251019044624020743634424154172053393613894103391026064724632614150414483985920048453497751353744742286472497943528408773493670308730051620303122049983172807592745082098836479820573434616838469685698790787383707576792733704379150335413087229167360750046208202715725766827009653045922674207112349937656301382942724711832841289741085254943155394998467462960130294626810829832191835842592362964903535886607349979007531976964920458193488578377360372277027358908516573354491694790652943398650616648734393927931390702079616896530934925739619295726337339370011403681386554563386961218965073051986444248072959299398298098013569423233309496575168522083786154619118023170174514615518716474388601745537769554720165561293390932771066116615710764732264984437436323580238766)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5648984399470761908671537314766475994470043253672909665369587727045083758635321728670770370213211074433557771130889150054,1287211731689061386546633809990270787535718814485585512,8238815992433418513743719405319116564704112533710523112360027660819113864158544808765182537268126563503808300,47373851183566570331949,29856964820279730287382827313307439,10147156903835050810515817777779075827882060534625179687025470107677934085142085292873960548903741342573764448,7358105799464284048512879370966444770799038353904650415074344027989967404947655502284451628163877322306461539,21905774932366479032794878293679972,48253119771931322661717924319475953969794498435499648955815420292775612821858832573497206603950274344469221449583,1780225902381833420291000263663716989779208128245776301598311816724281226418580435120392657279069803452179119750974347923911902076788,1595471651815824086181754016966977393485680878293196661,14317759063947192393405925795826226466360041347,497001435551116190677891877327661894438981738191619880398002167687,114009616956768081940358183704952290823501397630950,395289557171661395245127024742219326740637265996101160307301384827799437677260357582552774076813536160868031889776619,395289557208411127796034117488892504087769393215662356097514862679093600139408933850859869369375033657650005539921903,395289557171661395245127024742219326696170389078695924616284744438061369132233822343495414060003546905620568334245875,395289557171661395245127024742219326696170389078695924616284744420101705503656794717895114145350098771279255185760247,491144624437844018916662818417035190080972624518536910404875497362362692218726399968443106876394885736387207706600989357520674450164640610184751381937473361359709249535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11418877417266193044798745449072417359458684350478068490109198779159814092676356090452083235264741536881012806194324743115204973705061626075194227014388487209240816329531143756567519905116701558802591776955823027209180979563287792595307901304167387814001664182624527669057677746609621788394265535498042639620414501305607921059994334897592356106569807735794712201378832035467273507054177444543901904717492698996342672513520221550448155444443490446729362390092002681201664747833595621358481650531239381500154458731822754795016471685618501115879047370438780464234341300939741846474522197384163934219629973947390515441589971613565957388745144182962112026686589709367094853286475577434209058474984526394474207652446948065909261545214193562319622756381642744279086137906557399233717563941393521226576963182162528207965890359376917856707571819992681919343598875807077695564600080392335040111345100916807351590332547211029122476045051861567925310151414741144575379866600978662736400210727313796281784014020347943555267296805583840232394265532484434144235663665370091695575554845258982531833869614923829679365889651561469848007374432570030362101057284903372659205962060861057969761616804606097932786493970644659386099065992056896336127947990526115168327480075249245851475694609728207121932337736158333908615641444807599643833959196928800353842875013560477204709645355564831529324108679291928990653608738172725939610136185954751883980644378698260295282794274199130616562611022644199732889577722443249507956246556609966810156652073012591954544753899819560606923039999410555861754641637716886403625397518195888567835746927604121568693382235200825137965212959201055872660207327778403323159299538293595486038050457073140846731726687329042847397245807699282978015051672691533085797524073148099068038904655886931684377631674194344018737007519536466305916678819211617998898171348442210795203293184704095845044891519663798438101391321429386748571263535781903107640562059336912679467287578277546623649510135266430970130186957887002838086964844962348512242063092550638638652416453737334504958658120497865816719082494028477344280391054202086006884075069695968477512440405071368809476450731212622091242074779367269854239054852008618117712722724209175482567011254103200095862359524183305936753779397272431035365187188955627317504556549664433637143594967396682757631423838084410339529249685792311115939088851714472092771336904963613450038484553943234372972777458606702776434091761898996845832255864458316426985639946024677822275301559828776283647110378731097622580954362350215067847161622371168569225366914447218361284024172604732068716242363639909750614015140146224059931686866486852781018766766020836549543604375045565872778303925267691126273697073416772685499113175997533753483195476794448810632075876231288942251474799985500641145152232153)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [171958756179494520783724739080344020137597236919912273395636243364058447381284686989537326634357202278360263485773476358678225001,173312846941654870925894993532756250021923019998698481653381100500616575211885282780975386017781979386166849040122913746426372202,173312846961858250054585233017154665515746171324621023708703987481585557074486018331076752019633779201373575978222955068546719851,21156353386432479361071165655782849962955516213795075840536490786306407590681840820517830033521321281404425890661464346304620,21156353388898712164866361452189259408985706055920863992449630485549615755852798951888549195924668729528351868951227510399085,2582562669242246015755757359454466551232148444690919048713338373808100016141860071278387610827652271977974596964764983406,21156353386432479361071165382376509365576348903642084092989202365307049569130742418093851949717660358375594984734850593955951,173312846941681960256643985004423304029162571444418673999018453538774877408407625295148147095402981516826938472835527108383055984,171958921685603432344915593464432157933406769122109093149589102694126212560609730319932213614622628218314818357126903507349250161,2562385144524194609876345513474937624488520954521413752659793505586545319111971345913712524613048319861604179397545402482,2351397213461392682883503460878228635584088319663043751928642649516564011161997815377646931116893537721619473665653536784755615441011,21156353386435786164141111450902148739950287411240909958453634804030947902558853542469537083049451785052646171001940378493044,2582562669543299824812788263202617659770517063945367205595366060917853103770395395816156716056468218497939397692941770870,20991059103942202244100303485633258024133007684473124818788987365426429834582155097429074424406688558862467353014894982176888,2562385144524194609875798700769297439791413995929412999057542675296204395278873668254476350970995900283638260629088870521,21156353386435786164141111450968918709161165087454910208471375386568459654370084807271670234222101510441564797657486781948026,5890273409659585285854238808529779537328429984802203241652736689286904839043936365301483538883357860471873800,281815159004974888111431009471082799370,2562385147830997679821593686560734555761035026461339358126640768960932239221063912734385286005125072669263781671796318660,6037057321082949862597331345829113101539410144108973233571942375007667903113599393017964726282405904411369944,20991059103942202060589053678007346748302553670191183775334393737703327169046081561443033207100069850571674092488825436742106,367550364733101961323340660517142536667,2955837852688968134829869865824257464047804016870286675316457323951590604815419603604769496703535482379147445575457769230708326375900,291097155236839750183870429607280342446149891579019909379573220504033291198384216128751576026470351965679415022733768733591970273,281811183622982011441178789212788629986,312791155337426098744562089062176050846217220029369442825716685150301541990330597206010796353411007201833897437536739,93547390251295374581095928217623109174779625710059,10304583302193163913755573177721324,18172787150668271697775501524795339425264051251064601122659912244219889032538318256292301381137658625724057821228861701585026061013459455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2791895061643445861781845691136200368677506382260208717662995263721978735408217760389352791850038274926561144102141060829542123975446464949734103297175903411989223131227625561545180198383808589211959463163366152241949557150758537399610295093594369243849230181844172218764791732827840280670624078196927979044001459752879494018081581832660370524535432488971546213075289525810347697737983730429804145434200575445500698894046056183223865467711256717176329268776715136476923072451602510774306299190447757429942305290355290097052785260638467440600978202237628840874243962646428103460083122673180824342744559155739141393067097876811130953041393906491135483551561465456440495707600180333394096976496367824880722924642909223247611706922796140865774655143503409557101347441255346496890206452446176443309982339125803468343482975193302026379335755685747850818215298543281333517517656520256879850662790973231763742473091225625251130822706349943466567076947866011712669350980720296233491055466458696117805423089549673289374618131292551882286513660919568861401445868423625184947226719076308638481468486631575455404874105106653826994946453725661432352391413832351703210654271204350284012710083601854408065677287165549623243001421263084079468514519115630600011043443727369179777925412035834364560256970199052844318121492208274805757164246164909991860698392573727416935190055549202299772882348573315632954212061291896864637865972005063296379013304729376191788505817780561357705947855628543671983312374342418956172755018583407463440204064135153296385256339717893271970212972842787088017853250660556909416932738493758708380113326892611920300433056966368413253000485219000669463074174310129622429358525892409107316476736091849873391590485129779159650233171645570458170191476724195086692104239958041315463460797306088451622342465392709518346564584813579923692420382759853304665709446730216774594998159983614457566107324701702795724355085009772324844675428591191443686142110210320640183867069978957587516273804356023479767685282221451489338275206888214002109777608236207512357853351598919497189326170035943696304946984032839225106019106705026123980973717174687883894175384502833976205225029888210550951485006857806623765681364165442818041125965639779200961114531267645181760296368976111828110870868467971661072103678973257141459462415665486850175264595660718537744120959186709112193330825451329750904517947739928805166478747936489966844180138031079045122630397025752367767326977277838463186423997928361337268955244628071540905998310429810904900872474236107946643467170690425840784163590045896614868198185882613311326986364748685649049515261052973308750759275172568577222823941421730103386304466014632695170934958879118892753887979798003366625477776604380290549977940071752396941586415103634988701544350309498499239578990595332567288396780862917812058494441446253877813002774478458577498898074318954239252732841936)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [697767858859940210727222481934636820011603741225448499563713536532,233962301555048275485372888293210628643,171958756179494519280345527730236184562094519726944232192241129746456775092751481033432801544583380935284818680860302411403731527,2562385144524194587474249716553631194861151571068259738208227160497473994904318245555609975482498092360392694071143014987,2562385144524194587474249716553631194861151571068259738208227160497473994904318245555609813223221263147029302493132726860,312791155337426107494766489050073165595517673283358030940371074222850479540253236294784589164191509458621346437243469,312791155337426107493564955599658105537975016987700765897541489719665173532678977245493278143587613805342221140075086,2562385144524194587474249716553631194861151571068259738208227160497473994904318245555609975710285106136498165657114878543,2562385144524194587474249716553631194861151571068259738199999235755653596087620451053493118532581027963451510495673164368,173312846941654870925894986812428364722801450218635952889767545776595551182815765707806101795721590117401536683928522308299366993,1408686130622419101944590563166094823932678305105682496903288915984955021394775631868356772975580384543559373632924442200739999228498,21156353386432479361071164562124072030309034386336201536374658402403359525965243993603468965341152869720696190861789848773204,171958756179494519280345527730236184562094519666206177487870677795100007121634774747994499933233459896865126779757303936313303637,2795023010430182812169465217326270111632433226837697192663014473448221215882962429034067424757353584008486336230764370045989015364183,171958756401410318279462877217142002303002643798226318798849798420670123899816983214601890460789475873529409160673293247700902488,5376637732640971325654154253832998554658486713142859435373281980516704752111701490600272623667096098024838420956918686297,20991059103942202721195056539499687854558741836652438589910716167077516546376348333642526545357774481866249864822460057231962,2562385144524194587474249716553631194861151571068259738199999235559488179815195503103179828350550575472540787043320570459,2562385144524194587474249716553631194861151571068259738199999235755653596087620451053493118532581027963451510495673164380,453161253772615786587828076172232947696767398237109249037981697646651057676227943650808943485721406508913436731220573,2582562669242246015755757359421870990882065218697461639216520358786945941160609317645594091178441016731448494812295176798,2356941198758872125164690308737006928509638537580637773530061714221698992200632814692998228502134288803964348826299956525591198540383,2562385144524194587474249716553631194861151571068259846062823370115900081978107248778619003639343177551789110211081511522,2562385144524194587474249716553631194861151571068259738199999235559488179815195503101186067486511616269866772241905197668,95279745227655845215596136188863060357284378969005338395335981314274377533867103832234336692510529986402234853588693058170704369046951928421,2562385144524194587474249716553631194861151571068259738199999235559488179815195503105838284342120407218348401163881259623,20991059103942202060589053678007346748302553677605497093779434783503024303314389774588963037482196938120917927921543064691304,171958756179494519280345527730236184562094519666206177487539353499265656168825492842940991778750287657332985669866941451975369322,38182514079275646619115020581388938350396626756612356576323497825257304010021619544940975666762337890410000654955,360820050377071305521224348855500178716772951278111166420465981927684400001882275830660338953066592416929209265270649560359871085,2417939932029751967870656447963374883669555556444826273378244892687404427908253573998390272477600071555806077516659414672950123668081,60277657795734715920506488589817481797011841221226078897288924898237509426637172349646965694180832001493806719623,493794572662647593275490836275506049433255879359776742561816948381302914389265256051060666907868729056814792194499483,493794572662647593275824624992578361208869737254859541286356590427439828713666444880947241371224071374162335574893555,271466437187630982898257014798219382353906543401955605307366370564624980803974269968765023924829678184134166789370364783117837311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5711683620727375325065538124662830156307812049076648523555544307468886538392196204669303236625794129568776954605710117167670857429087137859505572656830981957375363044034514325896545408162515023450835001211803203809851889766832573463912459499175765242691801424528074118658518421336783512012420163935493177130230285774201578053405859096920165789820112837887913606899400437811480125615294019705680971228673293125889639820954016562020659966485557497202200702475476042397304249019499569455927636931921730306525654184095452223922056444009321231767240841547524067580069908972217955116865410729537413798648536351186876863291515659497837091013008532183923405289947527884991487311340516743034001104307657617985852390926967940204252436015698588760237204975892750193925557853208059961425811542824371250439183741555852233488350054894152090157186807079499937692737589152905871157936596286934708142336737791479309456602737810294011901488391541847997954382506624896768277014309923414290638535618384705245765215804256515616943581374686473197346795185142209022999149099755109409824919647132745635751241381924608287705879344545811940666586594045785540735525576595293000965471894808616143932769099099939668495666262061225583373999369014151887567205437370057589322423508371823876306729646548034803083246934488775680616641739149568481720772688587213111905562810683451910609218356591881337337593354527211185447307634028623122527574749569179323146836755569870607922949620382566812128703699849180451601570307436414126856566584522009993380212134536184871594402769777946311876518688087525663222146863029390601455689174789765509327758702615634527561100821082789287607605711854102611672399412610797193437383639047935482953362175243002348984192087413206985147409706839842193658043183436376706532843327735521729624556466138595102616671139859188972953496145527454205278119524925463041824823502224997878437900059986778434290515599743847953136068730724998518578472241581304893948914035895834452406069580656808575601226265793742010670085407814575130436700007725943837338054659355296375367727909275277882457732377665580985522222952990467821841476976033955975131261299070699717182332247147240621089368734010313765593504040905506340414063173481900461404018354149398152729074838927428596318007583973205094637276488684303276314821159003047445213698347803069544494137038874896676331281502687986937754799225468946526218011111349821731116675643877090417637154448867178413332819728652117461416774442358458370180297113960849257939369575331698435544522455671644769076407796330593871105707005816163428858481872092246895932354044230462645056736185406477762019900169008350132674980938361380908741496915266843128204453787097517137662849664225447740800204329189571306755054239088724304112177268335798588145262761918199356498187906034256916500618219639705034415904458352035195463360190180444546417454456861379325186436700586224954084307966744519356999596963375427736909351294479922267074232782236037232936078946025439187707994047376)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [680953650826733687327712819799622859334853395640175317080136354944800499785110268871764066217311022691093847925171210,171958756179494523038197155740783631714263023990025867621102646577903417790761495930144965489686870091300652524578984418108089431,2562385144524194643470602467960945955290050921133616434605940006210014568896388207510350764878454626868258003224574927962,20991059103942202519311176237888626915758199686522304873525993929877913126827061622508342554771296301403142655901048902886569,312791155337426097103857014500861533133498706627895891604503827267416974150588892826032920606188451535369257741296834,312791155337426097103790248602738182966449166390168425073242094184507834450097107312156472662117809904045867883668676,4660951425692828062365783280508817695679925339575287729382609784054220680195455822913904721687427634738341062,312791155337426097103857014500861533133498706627828485155014007119785197858399754100802410249580242466552258817533127,2562385144524194668114630124196014310047584027839087609241636127867944427617135115091198801641654063739808484380379292880,4991675295168767875983320196307,14185311615378388131500363707504828786997554777791381241284015034023864689286243732930043974886613,38182514079275646619123170715437161812652085281171923296024190562394178034872775264584635867983042850514180089046,22717893406639481161045791279457497,312791155337426097103790248602738182966449166390168425073242094184507834450097107312724399944106494931694652590499034,2562385145877010250961146846065938745277935288000501473052880296843521806056936809569850113822131428540182068573941900535,2562385147830997679821593686568884689505694235891468063605369530182613207113507770611213850010522410745372008843996931370,38182514079275646619143541075200506673514769576289754252787318333219992403671704080907148282627180513111190906239,24502874186641038083136293845542275,1723345525675856762933772133767,34401264526974030852446775298762120,295158683109100584420423732741666755117731490229515314557336740058673978415069169801055777801211482873879953120611892202863437194,295158683109100582015460992180841776359846200675451277204624682514355534679705388002299623625827266133599629889530847547181081995,904031575804392245143645056591249485087679647024522638,19807763923185910186584565801606132727994097925800982887073570958684436818686617440220692755553922644776149956164403569681136045317531025,3105562016171643459427353584681058638412174449689978811730777918094596525381713755353284121780775319383902737617083125985111500236187,2562385145726703525663621919978581222254058167315027696713769313125353125751269797032816640106653276513660000885289362844,38178544582783034213174665783271194132977546944815146210277880860878071378368814801559977706294474495545892322455276402877853,2562385144524194643470602467960943468491691784175357609690883372847781587220911778953614934954047990238568444203685225886,20991059103942202519333575599154789144988683057992801072068754103700683343713964741732706192377493334598347214806484225467807,38182514079275646619123170715437161812652085119405660471176803649283333041165342676344273781767450109381397554594,2562385144524194643470602467960945955290050921134389484123256705599034995995747879989935182775122107101218782384759088547,312791155337426097103857014500861229569245881298171170579880375494929064273226487206234933114596022562241321245975972,774433390253065519135714978133914375293463755782104194377947600023082137030065184211379584589993542363103219383104075044458195627848802012079527,94535325958626162003629361514714294196672606251527308944926566523280712568138366456972303807215716902398512164718896071264811787458927764905,312791155337426097103790248602738182966449166390168438240090743422351084225843170016921265092693258888413489144112554,9191202165521488237083715480855652412656110210981509527179885753148461498421287082479935225128830511020464028427494892152718657656806978852040582580,8018633400869424643857293537030911471951345050137335844154527407453433475337278040502198061533679781488469431,103857002795636610089257799051216472436833237752802350469555640,1408686130622419147509022446945979945689752763451142718993784331030438181666810608091384851050294443017541729583146931361440484926911,38178544582783034213174665782770531428723914069014177244252297940581360309607372287142288311317825585503886291772931188041152,1219714246018340898358465863508415755593154,171958756270280441658357443857252173015525854502060338863925969694346807368785128729088560212194313653962313753254809710492755395,19310735824332876508031026382448068,171958756401416475294420025163568850158880649297151292952791906479259738284557128846955443480730940019390742433517735768586560966,94535325958626160929302440171941760761128659604975907694038546713494649565610438192294759905156483869166932544789879346411176943794346108371,20991059129800971888201057236721140574534133260737794705306022455374198256193062585951059147952227950855323706033358122362329,30411136949499116242742625503470273383525812540836943534810891824504062550663670078920312358097118479475153350049921679599075,208418735172147711464338064985902234788147847225930899849185795353512978845796545387745465190023113299222694049198807213049006229247219574244,20991059131031532993098495480405678173866911400460328591214086443046634650835678356377486384408431681608271883587336634738151,2308629782568823608051042810886903964116457,9991681280132123353811588413341994522441164266,291121297052627109116717113934910170603,291121297052637989449039608999023846892,60669120781149981170811736658143068284333162174370542426105325,2384865664887679327631178403274131066693102,1408602946229534731732177849706634567141793845845524883389929727664596712895330268578349130756149862068065973000764643020533561596160031565391346,2562385145877010250951030043786430320862913651124996559675471655247742896813587622156736799844677212158817260868550632947,1408576152046802298479351449172839053614463767058165949958699006708293648955060609185218472795161031370782342498908020425041582364280230372287995,972117851174282999701770170369861183788872290156794636896437373465331197784335366681316229106526150829564,5618932981869537351608219712152263243358495302547797795978742420528587945280338564475305807054143992200914088099210962431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 354650200878784223559703154619353866314815396346265857786608785469891169288025451592123805701099798184421302972265986384075364102975686621092604791579681941188738602965695279584708896458358459841925802047629823290568952288182376219358065887567082425378289080406368425174627727944106592333992844080571884536368785637736676418908861554756097846375954864912744779255951988905638727475987239315116659896077496658867694398746410424359421107896951295528263255131606837827094065488854089834514624723994771777762741095695383028082863225824945753597955338992357467745031905178351232240910687340206844606247523600314936446011146001126720150549271230182393904081284656190025392991870661591448111407578320439720242731312286484678510465521488141203775042740235692632919929286288700309758404136924062655512723023736257495641327148713321285400263707081427413082879601035655304914972496935882131458942080451555790287272082881885749732868942258140004173793683623559907083019958806084099637703560711741471342956258772112343737809345662043075755976326937878519671491385178450692388889188993114529544072339006945355835416017256414814172606160673191389295146818265924067337525617240074296556586977023811164939245441456663751411389953449717074407714050789408740877981195052570042720266021513585193938812076704910343020743073145695985504783186191829008728268272182319798272635074456399450022229620483183681659049002667828328585275971271132198163481171644000557567666314610686282574584760724838516890072609982190252396390285528228159159041261859276002419517195085567785412624661528098165445288854131304161829341024760589565140650622366789721818144111499941696786117120153343077455378076951877426551091563868616139423158719769401079541385827612519195616324790311048342528479511083838541600008730112668918303738814437850947121908494330667271123236465376558473580786216929684983637189600775209416990240825395284608882157934886625348994079361921377751840105911764960053065493689828611430280675077043940402572236302786886408554951559697994433065057984349456591852658166611767511873577008620974413588269816928152103921367737945647781144121938252187840403940034031544675754101558395854611845560378851761541148955854845136102550940376601194228897726726236602612052493360529724305411786865579495151659006829683636725044807447662936624176592624648164238254234811361109610163055803045950031931931291322084728963722253848322414110672508752539593877687942914201803095082270688639450122239104898591749448175546943753577102400752586606064919252074845753118352980780238323048187870006038580452941778579698056188039924119551544067593614820577733460812587037319620075983563293610653240569471978059145953254008680138037559067502664585570017506331406986320345455670456813948931277095203230222000791509252956572028170688574378202442345418603669898814641053296090951696929868116858836519818920799012983509109300823532174191080982547740535216447659789168886189206477431013941774741885003182504261694244018074944861148195503710218424893514966135677953559898612239803108692181570107803135792024476768957198937586213285985374443988195410834827463053281563854191123668034375808821052879045447303398325905363108134224778994820643139246916646095896993362468303676280780)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660951425692827956434939035814079388476150727125531808633239480622229493410842229597380549035702887183918740,4660951425692827956434939035814079388476150727125531808633239480622229493410842041430494577657901102517036786,4660951431707867741022454155227893674949231444333220497657481262301768634482406717893273470977972383401486202,1350368048134462468674643500918800995755900,2562385147680690954524068359975807797262953203883966017681932962614149672882084883811703743528679520267273255350150735766,774433391207085711550828831076572522891520619663320675351699736539706155205168462869350406387488266394760923561719793449900393439939464563632045,33352622122161019534702818574466590873045200647358900300617293610606503855,1408686132357721331246578796923449579774812347667242870060365854101073304179029355519190273456250371965630404354764477548915853469695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 136618246391201499738019315623991190319504052919533803584574961926151884460211054975013171640449678538120179114758699552956147807765229583290776369476098571306361417907895013844361879075082496666076669125610990555722453091174883834679297214481186787301428728361979027760637218864711255498287274129614612739563787162500460931642025710222010410680171080637703735663342901215005887707908752060157275813533441659916931174858203131316475901533448174435283730177467150099404244808317959277246121062596260831102600503433360094444407175251706789547977009322293402204351120952809156300208116113660050342980345591055847979088025287034846246811589139506123268081148021262409196607309570164738736121805976539194039579537066812644339896612403699028129426936655542258935388829231601508044138542904745893021206688421102129392982152482639439258455398307021204557559355258155932524529849416076527599739960545369569110024826910153978534716558315595773241408076124105305524428565053767600918530073695430709724497408757527411814314341311280962677047370808883927583474008109341697839035463598897477356661913277838451457361497458075972054849189144573010006380239817533939259202032831370782420200122567465997885614301053528880494966776628981849092163228921378379271078283202687835547696466197560871646211249288181003079184778580630186072771901892595819582720277720533971027961865859128067575273793768472349058189104233668274351204977457628169497967574481653467372226845817072446680688192963611631304288701998340938920246799865086244006649898949255639652723003992206189759305697746260271055075282714512415575788713599698207973782373768753347811305513676305645866542761546506204853817517167678740465536288286385383159496981643770917744925255347397478521960660487954410173804314630375839840085932677324898860562570790328364876521497250091051707547642716380834076768016546121968043421972982866455136213137643852240762584520368945054872441336632447190865212461865199236866045858687742716781634209069845453661591166086662001723856649699714204091705536606059635731924635879208116125709938153444845103146544449549017407698122552898504188707814221577378893927756952800160814942781806078241500101277312733107819240239585933572011888339144494939584463792273477669292814566405588242358799912884563352340234564921459317496957473562024311752834043156748933860001278912468228362946176341552108086211175212274101464344589069106368460337115873327596747275120303633883764073011872675223627628430388863728316267765831076248209327855366751517773572520376541500284276137837852947191376906817835108197628562324792806997843439804981059102978173479100349694706897929058637076750929252575101440030918378817700611375205762576330444620743030904945674990182259401726994114816343662978477345533573184064430882688121)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797081644037650749394020273362851092618057315894608549741286893248707378177675894496555097399601237]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 86 s12 10240 (Replay.Compact.unpack 86 10240 41293786672053967975111751546255278545255378415121596849250911614994804355219479317015554304370662038388310890411695299730204728658613491778645570609266616088146594044932812081731516732077059375508812626597796592474072409645557841648785391320036518806354090864440084352283758579205787596223958065081042313331363622494339175124689984544372116397886700488659971360681732758279168383596460276968661327456564316186292423842699968998576833924130009161201)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985213827285582016180332798675364254809678151688 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10325
  rw [show get s13 10325 = 32566525340634699967247370370985213827285582016180332798675364254809678151688 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985213827285582016180332798675364254809678151688)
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
    (b56 : f 56 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985213827285582016180332798675364254809678151688 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985213827285582016180332798675364254809678151688 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=78 ∨ z.val=80 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b40,b48,b49,b56,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j14.mpr trivial)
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
