import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 653673446877058981934644903940))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 24740957888517))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4227349) (leaf 4325653))))) (.fork (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18143888236557)) (.fork (leaf 51129237069845) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 96210421899303) (leaf 61027123585063))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 99509359501333)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4358455) (leaf 35737953558581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356211759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (.fork (leaf 802244385921482852506127581188) (leaf 4342085)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4260167) (leaf 70926084087889))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690034775) (leaf 69825498701915))) (.fork (.fork (leaf 53332690001951) (leaf 53332689952801)) (.fork (leaf 53332555800657) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328209031205)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4391273) (leaf 67627415068771))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 63228563054643)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4391285) (leaf 65428660084791)) (.fork (leaf 4301323) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979483) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70926889525345) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 131405532487823)) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339626117)) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (leaf 4489633))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 96218610196615) (leaf 127004935774343)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 4473255) (leaf 4506023)) (.fork (leaf 4555175) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4555181) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4522421)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 141303955857593) (.fork (leaf 106115557187757) (leaf 106115557138605)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 106115691405487) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866543) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 119311441666247))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119310502125705)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134704470319301) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4522453) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 120410684874907)) (.fork (leaf 138003407855771) (.fork (leaf 121510733455565) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (leaf 122610245099727))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4555237) (leaf 4588005)) (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 136904835915977)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136904835670185) (leaf 131407411962059)) (.fork (leaf 129207851638955) (.fork (leaf 130307900154029) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 134706483716307) (.fork (leaf 135805995344083) (leaf 136905641320661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4588021) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (leaf 141303956283609))) (.fork (.fork (leaf 141303956054201) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204310388927)) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 138000454344751) (leaf 138000722780211))) (.fork (.fork (leaf 138000856997941) (leaf 138003004481621)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 11275427880)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 1597451)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 16 1 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 117661971955796)) (.fork (leaf 2301963) (leaf 2302091))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3121163))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743755) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3792907) (.fork (leaf 4137099) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3580051)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 38 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4137107))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 23690674200) (leaf 24764416024))))) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (leaf 28790947864))) (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 31072649240)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3022883) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743779) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4137123) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 23690805288))))) (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 18859016238)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 20872282158) (leaf 21543370798))) (.fork (.fork (leaf 23690854446) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 31475482670))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 38 1 (by decide)),(endpointC h 22 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872331316) (leaf 21543419956)) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30133354548) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 30938660916) (leaf 31072878644)) (.fork (leaf 31609749556) (leaf 33891450932))) (.fork (.fork (leaf 34294104116) (leaf 17651122230)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 20335476790)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 26 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩,⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 2 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 31475548214) (leaf 33891467318))) (.fork (.fork (leaf 17651204160) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20872429632)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩,⟨(endpointC h 26 0 41 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 2 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31609847872)) (.fork (leaf 2302019) (leaf 2302147))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2809923) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3121219)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3579971))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3792963) (leaf 4137027))) (.fork (.fork (leaf 4137155) (leaf 4186179)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 38 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 62 1 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (leaf 31073042504))) (.fork (.fork (leaf 33891614792) (leaf 18859262028)) (.fork (leaf 19933003852) (.fork (leaf 20201439308) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28925591628)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 21 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 31073075276)) (.fork (leaf 33891647564) (leaf 34294300748))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 23691116622))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 28925608014) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 38 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 20335722580) (leaf 20872593492))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 31073140820))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 653673446877058981934644903940))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 24740957888517))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4227349) (leaf 4325653))))) (.fork (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))) (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18143888236557)) (.fork (leaf 51129237069845) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 96210421899303) (leaf 61027123585063))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 99509359501333)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4358455) (leaf 35737953558581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (.fork (leaf 802244385921482852506127581188) (leaf 4342085)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4260167) (leaf 70926084087889))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690034775) (leaf 69825498701915))) (.fork (.fork (leaf 53332690001951) (leaf 53332689952801)) (.fork (leaf 53332555800657) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4391273) (leaf 67627415068771))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 63228563054643)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4391285) (leaf 65428660084791)) (.fork (leaf 4301323) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979483) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70926889525345) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 131405532487823)) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339626117)) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (leaf 4489633))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 96218610196615) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 4473255) (leaf 4506023)) (.fork (leaf 4555175) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4555181) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4522421)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 141303955857593) (.fork (leaf 106115557187757) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 106115691405487) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866543) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 119311441666247))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119310502125705)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134704470319301) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4522453) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 120410684874907)) (.fork (leaf 138003407855771) (.fork (leaf 121510733455565) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (leaf 122610245099727))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4555237) (leaf 4588005)) (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136904835670185) (leaf 131407411962059)) (.fork (leaf 129207851638955) (.fork (leaf 130307900154029) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 134706483716307) (.fork (leaf 135805995344083) (leaf 136905641320661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4588021) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (leaf 141303956283609))) (.fork (.fork (leaf 141303956054201) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204310388927)) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 138000454344751) (leaf 138000722780211))) (.fork (.fork (leaf 138000856997941) (leaf 138003004481621)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 11275427880)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 1597451)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 117661971955796)) (.fork (leaf 2301963) (leaf 2302091))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3121163))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))))) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743755) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3792907) (.fork (leaf 4137099) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3580051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4137107))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 23690674200) (leaf 24764416024))))) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (leaf 28790947864))) (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 31072649240)))))) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3022883) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3743779) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4137123) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 23690805288))))) (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 18859016238)))))) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 20872282158) (leaf 21543370798))) (.fork (.fork (leaf 23690854446) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 31475482670))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20872331316) (leaf 21543419956)) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30133354548) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 30938660916) (leaf 31072878644)) (.fork (leaf 31609749556) (leaf 33891450932))) (.fork (.fork (leaf 34294104116) (leaf 17651122230)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 20335476790)))))) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 31475548214) (leaf 33891467318))) (.fork (.fork (leaf 17651204160) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20872429632))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31609847872)) (.fork (leaf 2302019) (leaf 2302147))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2809923) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3121219)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3579971))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3792963) (leaf 4137027))) (.fork (.fork (leaf 4137155) (leaf 4186179)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 23691067464))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856)))))) (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (leaf 31073042504))) (.fork (.fork (leaf 33891614792) (leaf 18859262028)) (.fork (leaf 19933003852) (.fork (leaf 20201439308) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28925591628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 31073075276)) (.fork (leaf 33891647564) (leaf 34294300748))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 23691116622))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 28925608014) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 20335722580) (leaf 20872593492))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 31073140820))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,281815159004980933183323050757386932225,43893531317140859200334999466348547,244597423605445758851319034609527066628,244597423575720689470342858365197520906,2416720113589386319141960028175,29858083935002714665165517558812696,186104251986542214890497141950568992801,43974660955555465882030788471492686,204715715923834479875035254791665913937,252573765106094788093570493781053444179,22717804197570936019325552790081688,2795589178279578608743152335584827031729545696354209435804,42512821916204311943080085215842461,3763488851832612090560235606186,4536095224758256227553485590699,32886730854116157514563312765433374896712696565935,20203458982723172365131824190853300,2177945403340812686520137377560824216293558,22717804196366732980586534314741946,281815159094122286975633414628268478654,3437802969468323016765314347850968824702349884160299336286598231134450,204715716399240931661029344854877540596,43567269502090665129625028923592950,8511596062153185707002685370009272139642813275038715640960436210677098826671503708878679276884325,186104251986542214742670987781759832423,196739373710084838569004015051107209576,90987442667416494819520571505995040791294889070957,90989405383447105778284522057663342062611752980846,281811994949073091083036218040371122543,34400878286054996355003299541553522,139864740211,145237709175,143085244792,110339658106,281815159004971260743622292214492959100,24989711405599679413259709092335998,147387617663,42269670743487100654289191162679681,244597423605445758851427121000583958914,2951377208353343733151826252163,149531234692,129667010949,139865002374,149533528455,129667797385,146312696202,301049833310039371456188813,2341300877964058310528334680027441021751694,42918648374063510722972253082227088,232140323415797669238149522,28337441763843861025172,212692057929625910616795628322530791830,3169281252668872079474821173660,28162481907782143776098794975509161226423781067921326708156003701284966816,212692057335377215059369014069516308900,15482488193981740907569669223331543932977006095992460195599784442374409650276478849469,3624840776063483376198047175102,1644360053834124851057981014944967000494527,196739374185455023761037313553412002241,24016036828635119678110564402598339,265862232723678548598829126245079847365,745362189180072965925564339606533582301836753786802663,3169205088866370713557492830697,14767050160077020731847764591022574,265862476172014914599720371987679810031,186104252075671479867369263687937561072,43162096766047774152942870219264497,14767099704276731354312428781736434,126832543322151890070751912813074723101727764451416629015358513684600421667476514480951799,285804709201814690946484862032551547384,127964447986412292359723814304953534875169020000948013776976243423706513784858808889985080744630096383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 286138590533783365365601593106459661211295711463926436971006621605009955298538524818655635291275624792222331223855010799835647124565211966482941426702424316365367613759160754847316437551645136777604941425398680988652048360710060110754558214710400203274317654224913491462111334473739981253059192122155785716590563518905605773925155608460980876481582760159633905758679254704465308687362904531885855842094568498097720553611294727970631191471819081878343454534730660575895801166400655728234363773243560841564210558865741520585853491874776793322601248824964319456122943927587405284171895280999018906325380095494774987095301058902331874673989895809514195012585805439957454238565027926444528076210153438109485739245149369273553294747699690249335412208794115993815451712992352827182328883023609558875011342176422842802599655278919359255494901037956816106262215077192140494202007108557486360109081844679312964100499256162693111802286792405741225847516180763542057656072494179758206808102306054830241973235100502104971950767630160262241148076740864117511427471704849217364458401671625164705636683143215813124634304386922426223044521575805227417994480485944149271800493183004812348892691356158863123637223531858075890585411869978385858926381108810494979413300526345294513793386534481809418097147821689183624054724691337333887995122493307587283512304814526455041461600491291842388348881657527769001697457525232977021228227955583024012622965285202693741495014407220141994018671979325590127508987809331735668155159555481691678618249919804459226671085199325441719323379678909336349253134234250026372435353267392290918008139863031427553956271663522211366785040911457874855239467416525063928885441876364619553616292412506562021444025581638319725213437729475871168285184731172760463710120530497996524575163768715538719379941282507766023861908205043526270296712328272675524789037279674141219796234222953878309645021185969578526371364843974591800615457642006806292391208644737915238846841322967899656812522183805511956574937284565791607446780244302659601131187407979223069951588756392259203785464575262229529631660665054327353905431218488456411489527109189017818461128658929393916022767763219273800241098934170322680907104255539326386639092274066374888927439225680374816587844526152139561066173567567687344594248281335610343899372492196136368556197170912473728639912331219767973468475989365498976015782865164332336313171677284308973833604513591278350551859216916787778392878871876242699259130774460743469550325257405673286594884758848641864783045582199939983453671118892578464283211011635216726425744164885786289136720118101418584021063922258185841761271563102465872813314543879641475260462237960092778345766337117884150542590907859576810781657553400378879462339040142748874502360998289304434784164223406892400537706950710649210656185427843699655766377258619676901832660821747924414018010638569106144088075548966516551656246730347941149723317948096600276230815182865091271828426370485058464947979666864107853952249053430428320769798038297006221951976960594824866399582159260142735982417438082929878399259314019834636578637898326498617534849100547982)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017109,3149471794041146863022618120860,4199373111202938668743448072861,204715715329584574506237204186199102118,244597423575720690355786573903255999143,285803329829594543882776625237187826344,25962722349988821341376621411570347,312389269503778111859021455581239775919,265862395022569459364472591800288678577,1414231471828746273086999965950646514074165290878498820620463910554620397376407167809655415903314400465438318972741569971516382220980,37321971159045143031472553543996086,172635677713447838004886727193133347596107852683729587737775769422055788601003483892395589097872341760205087219630893519486423736,40891863459700451058728490971697850,27586176758401615272575240493470396,34887794776707811614253449079100096,41657524977320113908159717963498964063937754141380,32453915510860388548481635418870470,285803329997958016003047179914728379079,51428270752460559489460341073325504070071970617430727914689232,42594189297145527381072347183256274,60728596319620867628450243981759467963054150866804275540643235177856478250531961448583828625360007567208435782362,1263261748353746178682265322539703973188317,685879503176845251345372812823532823348620799315308030260231698567330392534262932250614695417247516458670841309270752,44542568424457712653901311507501794,200727545010123037155373195676716569318,19310735824332138836455026089267944,127620898083944846210957579930529698540,41945152189828673927506035142103789,7449854708278310337096908064300375096760723001673657047237526428983868156316784264097168959009738175146988270,204715715923870748239973569215937516272,32453915510860388584745727925981937,30830530399281991810323858977592052,30830976061325863755319075577107191,30830976061325863755319076650914554,1137509385371621685994188157317080332076561649256305404,676029001627746631542303052798496919897350864497691668593244625216268962091388629597761128853526287548469184311694079,1383005856507937219655295756560047774142849795557298946,2674044785497858175912212894467,32453915510860388548708139377627908,24502874146735860711267074377716485,1644360053834124834132871930343378427253514,256314707251108159758799627,265862475865002157194043504385235358478,200727544534696031564392312861161362191,671103750853197321641569184225213697070858203490850674743452459543431317956897618843143990789845990854888216449880849,4199373112531194322840518398740,42837340469862738669863241236419354,43486615319706200879726026239841053,674797688934109304067720344234602160865084429047456810368572612050079354372975482337964078251241451696213837823972130,679722939708658613969255224247120112590719396456264991202066148725610069594412633664390861533102066151314666322760483,45110475893359959425771834543510311,45434994447018386152554990564086568,138791064361,138791195434,138791588651,138793161516,41944676733798531495709248820712237,41944914447302065171209562179834670,5120248157181329974775091893039,139867362096,139867099954,42269195287456958222492404841288499,145237447476,145239020341,145240331062,145236923192,145238627129,145238758202,145239282491,666178500078648011739233292773461016446080929680075306926257551865207531648514326944907562289805058638267527314117436,666178500078648011740034304212695745345223236082042493909958922867900602735460467516717207507985376399787387951092541,146310599487,146312958784,671103750853197321640768172785978968171715897088883487759751088540738246869951478271334345571665673093368355812905793,44218049870799285927118155486925634,140938351427,140940448580,42593713841115384949275560861864773,142012093254,142014452551,42918232394773811676058716882441032,143087670089,143085310794,143085179723,143086752588,43242988661935772078342186262139725,144159052622,144159970127,144158921552,144159576913,144160363346,147384931155,147384996692,147386045269,147384341336,148458672985,148457952090,148458738523,148459787100,680954252402295941443837932811014871622985831906499849426738161891799677312825780924187912135386902003570012810482526,44867007691916920606535985130705759,149531693920,149532218209,685879503176845251346173824262767552247763105717275217243933069570023463621209072822424340635427834220190701946245987,150607008612,150605435749,150606222182,150605960039,690804753951394561246907692836050775074255766724116211093725235242861107755700083577041478699108130913771669808059241,690804753951394561247708704275285503973398073126083398077426606245554178842646224148851123917288448675291530445034346,120970619681286611331872368094529950571,127616759660223279954587549687678735212,43162037289307330768059620097659757,42269611266746657269405941041075054,135590018323750283076860014856335922031,43487744333112172858460556668048240,42270799756893072633023721590887281,44217594224227918884573400583508850,44542112777886345611356556604085107,44866631331544772338139712624661364,45191149885203199064922868645237621,45515668438861625791706024665813878,43893095480028267547037878207058807,44542132587345121000604190248211320,45110416416619516040888584421905273,156864157617870763629943435240900662138,45435014256477161523720047385777019,45110495702818734796936891365200764,34401264526974030852492955592594301,25963197756440607443559670334100350,60728596319620867628450243982184552765926576322526212032030581016818352944591398061087195280807961603453854258047,60728596319620867628328020828532925978304759814735216557338466873324220480798358140694611961055213339770680873856,37159692081219635016118158491751297,4700815753673510551616470734842492401066293139805402957773746221937192368658558869165438398888758693466160592863105225602,2931508511770125558515583161219,2931520601028285667213412930436,3169281252668908119266956415877,3169281252668872081673844429702,4437086614293784211702045217671,4437010451524426632295009489800,30830500677841897104213320446415753,3763492480381300689683561190282,2614616411532981747643557483403,2753282622960706511864854680460,2733473164185317259833700914061,4952064842608042356492755145614,2931567749578026538715247285135,2931509719957967308410813944720,216680227991626146631373964474400740241,3684254645279851767947855532946,4714380351965818014969986159507,5051104882929962842485103203220,3565412399737351657696087249813,215350837706835706419815510222974325654,4199315081582879438439014732695,4199373110022220940639400629144,4199373111202938668743985861529,4120135278462438794664872776602,280485769175771770241790212776003834779,4437086614293820249297305211805,4437086614293820249295157203870,3169281252668908119269104423839,3149471793893482829642153792416,4734153542523806885168571945889,2931567749577900431328611144610,2931567749578026538715785073571,2931567749578026538715784156068,2931567748397308810611199841189,34400878289681773813847194585011111,24014927634359034497631122274653096,25962603507745050016945417319617449,4437085405367964597072870511530,265862394982951749853871815225852302251,25962722369331634563314672255538092,24015403004544226530929624579445677,24015492193046716318264766279848878,265862475865004575045682733644121641904,2515525452424004570348145317033517844468657,303082807254490927556011996220332708786,354249240763109628732862861254829872051,265862476172014914599450145013847561140,247859458934640286225929141,21073691127130765061611495713066610584251427565176732497574023463794231886716209500888978488482183042965276489959619541701561,1285039817240131705077188394680181790086082,34238985495089327314007140776121283,285803330275256584802972368094839116740,10544766670267242479508822560052658957732427532658234889158,1644360053833649465157786344317817163551688,30830976061325863755319075576910794,5457334272644284512169713379318619136310374377994041933450631223510745669651003646244673030162740586858093129204704056268,24578585761781500151157623157717479771412005294327582060289359321031984952967494069386888739663290747447837533793015511037198530607420368,12333141215105301099870099038016467,307072357441409075894304606987517105109,303082807244587407241764982834264806359,34887794776707811614198458733532123,303081428020921273522829946884962128860,10055269136043031574286800601363546766462615300521685256590642840936304359804218836919267520036149127859508190,2814898823222011153470953464510555282019295,305740289611161949215212099532488086497,1341079759840499971006083916684386130050996685400183778,36348613544294975356125141701792740,676029001627746631542536725273890778437276243441766166364197797627484785166125796235381829830217720660160276022268901,172635677713455227234359536421509143790136642825778851777952477933607606629897999913945505950839460968202309569384400796816348135,690804753951394561247141365311444633614181145668190708864678407654076930830437250214662179675799564025462761518633961,25962752094399687139712835882324970,36348603708474949747403141386605548,41378641290188386404907991969534958,5689174254785353423914545989211875086315951171216150893557,21073691127130314067980926370032840816429762161491259422974136375708713040233558294245858163127488953885396555906091514434552,21073691127130764988145616941158616944587362502422081654439562644011600923292185596435968162205050288866817788588607242605561,334986226650931676194563843172215821307,36348613619248819020208302120735740,690804753951394561246907692836051200084953511730849587111008131110935288293223266297031507619551459309074600607978494,5149982904463071874873768219647]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 149655734528828631744504438591894801390520336480621422705207509622658832635096393187421287099977368503299716846725655120386014758713755596650111490376950497744432276402576863843263964391053381609873251526593846535443602435706313468201844307864455996923301383279457230278595042028196821750390633759737062377055934806872797749940438424900241111545512815903093881982831385630403963857677074336952764353691420800337664907419376676432616791085897416782882898065511772642855472132320062312686128077474779663254324530294604979566210733010870015592103091432951040143015406403817434084838545930467111574685886340297193734225979567548441955822070330604075452176013533023662393284890575772371225648432210899810033909429609950836509760417445168203487228321804311843735367845626306826316621220824975110585770254786268501810123871698075965422277723179030842896282276466004342579408096801702032119893437356892708529110019592467180056392624103821422972242343860382492710659501992049719964240809261671513294538747297113069319090141199158428832654741239904768251068609550369575611702849749098071188347743704357190641702071489631104292697538838472914954607901310586463305038640150799821109655115495074391298204316869597422898282226048029083412287224057314170334319547588206042844113966922437045950517781907465664375674655645807811319184481243514799871006034001833994147093549636533621361444467164010293331306395315060317421142817310989940321627614412859016982801626451939121951455623802965616133968585111458071232808476279525244843132325688327531180571260007760450710067113709366950465823351323864641588938297298625194924031519209794652301778688942594288998476076685938021262476937854650898785259782423874390536643026195072989920107004285437839533271995446589341454775655532559956456666139019905275010419789126478256514203084957732412816017714704139625226098137898439227418805956292756319089354589297491053171973832212882147549576820528289846658535719519257284425898467344762254529642737018810505565566287473648745417402567631135232982365248985537927268168854332440574535772681401605227247145967571425744952286192768365775464213469698246843713747132532222108888644965442441614335126470138145301072380850355019760282356582288951308287758137384998138256307507266410864320818847477083885575371895253211607121529158046294308447678454726629759171385033406002231163481032752407448768975672158444057893159867124220546021576331367998569037635877245111878479191864608715149630108989127755506922521567746837224708073581177724090340810474636701427845768055391502985819183363057547299366602771281775559376703842403664212097709539502607522061987176853029965059296145897305553314828381619603891113621768023170681989832623218620047170999697326562168184453777788415848624154620743776935153826123804019339846554119420729605284519775419652382381366275308877305786903857194529486860881101864575013831122484105563231617280115480480739411937823458716339766959796372082412067156937875545990882370429251162533952344441537937020483609861525797180837156307874269217529378465228989899065252692461390425345336518722659517162576996149674389879015493229364777603166195751683265526809888042194619262996674781288166400752010228470563570199153758635335041564839743778523977976562065296511529830976009137181998394009451570277660238715881645691205225291070796677559048102767336469115564020161242346208140596823403834579214405954591539874873144587548393229266309035984582262527473573392451244277006494096414172152963636391049498347092325576689742303668188734610944803110139863538507612049778270155694180983405175910161120693388935228611099326646552585863341149930034956838840729875310394763742032274543249861457018287000534069307888967608860088709245775615729190131176031861936527551779954906749784175772350894672222272269226374587945798480909050572595445802200050418077144056029338402601136307356858057648)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5620408538847735341439116704470729969573630976,2068999877609126981555367684919829447742465,2945653665003042088581688901435088437089282,122968356709786016528991761291834823686,3044700021336636636789953378976193446219396826746685163126956591240518979839411599248592925430363862992162274326686283627441720235015,28559851265248772599960081387230218,172635677713447838005015181034680654803576956347299889284444706110363506464841746036122309406775778448430760997028037693586641936,2918337352985941592881362857022582460322835,204715715923870747649659740058528388116,24015403003335005581428613681812501,6253159552953198250937052569493717040535003809318165025819,36997412994932088985341109347816477,11106822023785658892216962400896255718054433823,32453885830526723783090145503745057,265862395022569459364706811967602955298,34238985495089327422093531833013290,1355847794928472533525049162239740463551533,680954252402295941443837932811015296633683576913233225444021057759873857850348963644177941055830230398872943610401919,285803329859305104825625751834766808192,925190923098082819306153484276618161587259473714405205215093850167407997405147005699234091406480062885713328593440623565644370140335232148242010229111362696,233962301564951795799709984695933473929,34401264526974030852426960467104906,369546073282943220349425811689477051533,707651731466375801387840662095744045099992340353301044049676276891,303084186616800300898129499820508058780,25962752021863400093087530986476704,32453905642403350847595833979311267,11585384217220263078551931126133864794783597670608412500936101650790532228302311373907288861902420442369808649407742425930863748510225753,11689247383056715914513428096679171989715588266837693463315981146116743601779929498707733948391607430963980157289927479544017339821819615046940071262,24014927625896553688260121381279071,4150404648052083754099597222325850096422857115959248069994809260914648644218393959,265862476172013705378482625205320029669,212690516020761455292179093841878455782,38332820853851932243760077327202577142003864365275773120866089249939171275199350152619484464725618337134743229927,27748455804794756830026510030837225,751327671079381300143742187551609514912241527158019562,1341090721102943288314092574014885427822098032524432875,2373971972710146969380657909356829996652012,36348613619248819002193903611188718,244597423605431250855607527588131935728,34401264547527393225536329593558513,303082807254484882779267842521732224499,303082807254493345407687254275701085684,36348613619248819020208301852235253,36348613619248819020188510105638390,13634463262497674670377499218259855244059166568577768035831,37484250253795169763518807280129529,41378651200962255191273814338541051,136259906669278315166509385244769523198,212691246425267837949998737856731551231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 39940330544424523604581404990919556837459571527474785119739092525487309241926856565658594366444887370628124282341785437380370380814522753177945385366108597313732000452747635163432858545632416107130229784222483110243198207728720137931891048928692484133281919612431935221898564786863234098044672655297771388173091710179689162293297597447594717785194566405774722113193132306454808927464729043743551359569968087511059398686020185604841063206135190203995201284481960857429881694000234634705998264868078837653944244183396070317876452107943400080281550926898780246233053257862755635848109010705173268419990927616104569257845808243282023630279773252804535697929128899671780374505157247708804354906167373638898340647163791091385138340072538744513149969636450201613053166094427219349071050889920631469294194344344472233673465755623105694093610528172989835765293715024313623457917127137172095830892303705030520743044154121891912788613491578395875112103390766479977276935766231967114221635250415880726061424886485357270423254771662968655832681179392487645880888795774852321635800915079666077962237094838860518525444060738547979708565606387461094035948519625523600778618137882441056098552164483778893400108671845563007297201572820884576046089243433069898097477355454582381421636748117981333484985886762259092509670717731799375005324894643638685214428622714495418753484600209025430643939196379373069134678752786668772165182167931861600013963285352899914112423552785391961798187827069160199296284645006984490192229356564098689030691060805489726211831490965240214448716206606767543490860759595515486078124636018036412797221692086058916645208049402822436666185760060681004068638308907355269867227931660288577633030406789412496566924843303917805106578704491935527643339312743242695401299370845582861064033322109937517895374610644072883473110932977493854269463605485984004354368764823230461171435797089448982492328270643962325967334347841395168647297209058428376282731433470699058621641985221551453350394806969924942852956677746462221406774760362752853555343259120278264543140407291936418645504161066761164562044595952024066310232819374422948717576249355772040345514865679052209345582259014700464504304802517423801675215476553876568808988389064885700032865487209032024048108158616755847029363988010885485091638160135290915923264829349257496833258869430525652179848353066738420958427637407970870361529506073398916498718295671914519131676286048008147644193627418845638751700578925177394950688434842009289235489690595622743002304263621666720407374727586747768165843276520910494721066923704056499865326839307538512605973099786699675173318188262462093858790579123469324954135514280456643918548546345773706067063717971950888644179981090152348334750377057061870650472005565235792430123310156098937933349404522626929129595121428874376541987892201870898531264680078333413312543815331897070294995339951829023456293625903933475498480085443277138268692995761477920158707549916359064741068247487084279680527040891701346975773115908)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40891873363221060705815666282468891,34887794776707664004217072038155804,265862395022569459364706778952189351474,305741587804222453913786439643521488580,341258444614200906683808091031364788934652587824748230,2931567749430452586125570873032,334986226650931676047007904981048891082,2918332036073958453217871385927123748329262,4679299420636222197724618814355783342529768599276827773543223785125345399508670966317668798342207862971930415,36348603708474949747400941826479920,1673841545951989847976127979522850693369391601052518628692418147641579746900568827973629838098858321915734762719122398924595362279160880857978675,5538029581334500405598101291487300515901446362945286718281035608685827053821969332628243008286015982518452957493239846708,45191318289781158529746954191279926,11585384217221089469128703570705902343708654897537066271381414263699314902809811102024956573753221180564017442188870891619284830876964664,36997412993724048717548217946085178,10544766676478624438165159962418319496776630366195948197691,2931567749430542671314674816830,3049099504547007381474554782094345973372736,2931567750906282192812317611841,36348613611995263976402144514283331,172635677713447838005125268968248178236134275628850170285133572010483561368215552275524677077422527975276519107110376213256968006,44866938387828230500183356050052935,85178064500997042872472319033092063620190626613237173457098570,446096283949101959950210894,353583896776798888393265819896591226704,21073701216509832480248086168500793706229820336187967537929362456630571954674375270317404615339843804451688743479598987188049,52093929536524157818709,666200444933937892474241094930124989810684773219192373493883395336861716264674278249546949267886756702841164573808470,19148843016445345784024781799429977,86177519450,289791500574969112473386972039515608923,3971604240612295381216374363997,362234832558000212017263669949102102367,285803329829580036330057194135986018145,36347989618887069809970807240136547,269415772397458143863466829732639541073837354066745189,4437085413632196007489959270246,334986226591504509679803576414528870247,24942005123929303596432286114359021187098163944041693560430721497763293435474647607483920665429184597778252103487456653285824029891073899,24942005123929303596432285061789940359078704691417995154086976956484578401262251841264860445973298379822426407680257498561810025628669805,200727545634048443732645679314963470191,364893775406649245656377290278042670961,334986226591506925170187458264700819314,206045106109543777319787973784808134518,189559041062667210559603666870476530608079144138924084536472132751767483167231095420623215615483280859248616533910756537588094841,24015403000916416018380011912566650,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469304659762005786019776682917066788935548,36348613544293647100473243922863998,24016086405474498940258565040117632,24015403015424706445376282910922625,21073691127129862927617964654118822654187281469758213714083732390087139302291320934949514496624463732506621352800837005580163,289786957275600183955413390601866614660,244597423605445758851427173781705496454,204317228719020769252629842365966505943592628476471974735864418145634562310230486991736863489644632258517879871783624610400083880258482313098,307072357213619646037375237846517356429,24014927634359181999515119844038543,25962752021862366931282223063635857,1377018814961397298710094143134070100016189727008233362,34401432907372293315395946845312917,196739779833647096794409754901029820311,24014927625896258540359344638302105,244597423605445758851427173776336656283,252563705030939839788697532302248220572,334986226650931677965451300636611843998,269408099157033899893044085076450046244453651451058080,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469303995148007893561545083108357295937443,305741506674584039602324779197553579941,265862232476086909831791068532863113128,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469297347953294145946093188743656988841897,24989711416483701102559725712349099,34401264547527393225527532158752684,2308641084901188711284208685226702990120879,4437086614293820233901189404592,24014897915335315691232747059419058,24014917721167018437698118224189363,37321971167507476194809173950994357,163707095806951563424863613256766459896982276577208,303082807254493345260005092149665470393,348267877318712142683245419468543039419,11280538133259982205459231384879482356524236259778277808060,334986226650931677965451300632585312192,289791500574969112473224703885473126338,21073691127130765061611495713066610584251427565176732497574023463794231886716209500888978488482183042965276489959619541702595,34401432944848993723449451261204420,206045106079863439670147300489048037317,730782822886642053953170308071371646784324766456632403321699436074840090952242788796325470505262541751600347859958132560378578039626092708557462316723050438,265862476172014913714006429475520649160,212686864563100137711684613937781184457,4199393661761154389335370635211,189559041062667210559603666870476530608079144138924084536472132751767483167231095420623215615484092284384572348523004290756876237,359053624936848659371366352,41468604950067456088020,8018642365043848071976391646364935432922943167074871621122957353243454588115170723998642007251807600726087639,965399710873574785085335967204413780412128298169956235866654376414677492749751182958851896331577633904603,117846644393746922007487300684132541554215482724928444628061131167852003325475647226042219178754152416,334986226650931677965757552016664303585,217312814856357007738000879171126880637210350654802268713317607341940413006376824705557224358040431424839134116909658995674945510,63885037550868899486660372608696339892903671243235368599902411861782674295889813543569774564506801280598480623592,162184233775764140360870569237741705194,25962752021862366931282220647487468,196739779833645886687998519554443843566,189559041062667210559603666870476530608079144138924084536472132751767483167231097978340305714063628618984040402265438958047565807,1552867664385369788904273239002943738741384348786066100522779711502479222105957133685745382316594519658445923026928265327032848717808,206045106109574001498440136028421134321,281815159004974888111431000675795245042,204715715834672573900997489475398572019,334986226591490000208712833665045633012,301056917490305010374023157,20690524018932312437068145140307959,6277712409604673759170765753228950903661145056460197599231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 94186163166997745465721821103029448743027134443231743669982125029065025062910918548576299655069076538606098909635589983937652355072360271100052952915131170045785870552000268690818798095261045010686185828029852489698989573664421725649917841275552113489119698829760454499728494018448040377352076332672540021465580810433644852417007527645597981324155924639104573507080304162855594930922574992652834380288486670432338321563788577145730935511385667863149260531245760786013747001913660255446304983764222880136015515676431697460363380001382589863695008925689643992446387517114860011052811329304337150640360288615304527235126322789218056806640097993761252421083834180149643103707217765919423748607997452749413848689949020369840171528786395955676538200962453999624882107915189582859395812650477445221505268734086236564832320927266733297217235565996054863392431493743953591353954979473611471103360223702541246169120590947096341233280056334969270398236681599597180351374500475790215302076027968605216237813784419173700978657281522062650128362210842335433659890955131424769061759908774148136992175537511605169712372867373883129609711313083808724660904652614388590822191541874543278720917888399426515936958681030954940429477993123635173701680180094951301037247775157378715758109432560634086858753319372023385732276145954021870672763987430107886873078255638205977150317152605780336096929023116322112172450865003696877269696712355699744002770138272443481049866011663495131508935563948929339967371751702521981996437605476570628518269083585012738970385565697668283351765169957976730407124851632202840026759420472741829400168875233132381565211760773165170109584438006463829055255618243232446254037665334340566360513219144105265393310764679430036443717407580984265571171850226403934785543194868101458138229896657463260864090312026263784880553549093897061043508896074240403215267832647085254688585617055517474574415440020832809933543989521509610172737859170699987524741922226869820818738218118526768706232280483511113206679848911668458245202691116162248854764603638730018588784259862893476972755475514161674800813679779368730749237764763999634847414353072793278031345250633170306704344102477866993387799708041205027498068196802186018223432051055139922238098675141997086486705716826868348726981870453861357389674719458206956748754770005185073346006812174324974001935863286733395529848929131535156265720180913247425032354315594481942055804548228847574554730633601868289648575214940395940612535711368182040308140197868573068518969227953213641779968768095247495781459555709003841030910515508518341868347808589837582513405527667756151232431303828234832342824982758948440422752157315949067489293050565965585705294892928029305871919128330569375594134215656291397736066620471535504496549874903923343550737564315327174107086091279747456538112222802814491512167069521641315373601176390899061825250898123560785418843034062760835566277767753518763928281632398765500715121745730221288649061217604448084431201091712904144251193029033485418300234960842791002412945538886018770724650785440533306465672699073047472749112112299043254906798739639794398763725471171161218893471722373778360451552373637158725930145061858234751431401253464505236631120757115334256859069316895844094909839531611435719181386786665616676956736038397573851011064)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41378651200962697913131583367780387,233962301564951795799818071074105235514,34401264547528721481181629229078587,26449272401929003310474641363015746,107672401642208914668847549764440535324932992090149148984907850,40891873363221060489669272447752436,24014927624687332720740317417150710,24577648596717036732967172702772749349591799474572008888581333981753144728635839886566988661615314220985482597031995137994226474999191804,233962301564917944991317063940371912958,25962603507745050016945417319389439,3169243775968373949579543353603,2896650335486922270927977336381814061734148,30830530399281401352353118770600198,3169277630613869768457377847561,11585384217221089469128703721067696243295562062880144208335853667213866135036639753539471436943092110070617016445274554474689272555346186,265862475835275876673440246468148992268,372204529363633854591404245344308795661,212690516020761455144461021662589786382,354244615838900884223001227105633671439,307072357213619646037375237847322663184,34401264547527393171484336630307089,4679299420636222197724620150007359274713126190058398185862310964279401074209850641654243157102959764812437808,334986226591506929155026502343768938801,679722939708658613969255252767613620705954618065736734295120859771204192108172720492150303536665211852380813918312755,2814891514334511264904423498508034680887615,10147103151055498116387143433044408154352404527027318263959482930443194922527891456479032138349135403382053190,3049095516132774056459739129932759820212551,359057019408000589192337738,303084186616802718602122595749840820555,680960565358154879544880902586319252699052708629528300187352966865532681964195576001411691412161392166029569768397135,24544275313399396749286939520594605574879396101070104004123449582507853903938820436772656495581087443364984010230111083272532,10397712944839732758694814219043663098028578043409517877590,303084186587093367470663023254363707736,189559041062667210559603666870476530608079144138924084536472132751767483167231095420623215614818666950493887088121974073793288537,2177924133907869592566920800272141586536794,671103750853197321641569212748193821368137835182613496413357541547925819353243925899329751093342142729141721816471900,311404877230085832318585835078146634966023654174711842945283397440808290113522422658422502872589541053647942911809609847709735261,265862476172035466043487901105787509088,1644360053834124851059014032613095539939681,54455112777958980426082,573830048055848456007869962749327685677037736792651728243865505607567427814765486958671620125888852650795333708781924,484814970777868088527395173,21905774882800077508576728058009958,26286983396404664655827450216946023,203386325559850936588295129537867520360,4199325962653197797241613719913,29858083936209869489209903001540971,4437010451524300507314308258156,4437086614293658086721343986029,24016086405474351366305971874011503,29858083932583092084461992395839857,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469304659762005786019776718950264001894770,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469304659762005786019481535011887436110195,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469304659761956262373281021727745597610356,189559041062667210559603666870476530608079144138924084536472132751767483167204156291514620666257505981550567888723990905832446325,189559041062667210559603666870476530608079144138924084536472132751767483167234088575976469302665920012108645967327206476368419190,32453915507237153225034192329906551,5308427139790646515001352919416,5437272044353652465894066198905,5546266388730122256313482353018,5506652307472990087516710377851,5397655544949697129464526444924,5556111869978225804651614345597,5159874335076400882013458012542,5358043881839388128300522248575,5437269626206829298261298420096,5476883707463961467058070395265,2931508511032147689380639906180,37484250253795169691344663130610054,189559041062667210559603666870476530608079144138924084536472132751767483167225109109916708237130967732032937239911102013050558855,265862475855098636879760462186579237256,14766287503168018347323481265510793,15577583899403343360427663064013194,21073691127130765043256779348328756980627983206587242611595015266607060102523240762375510234095244941505732504595583662659979,265862476172011286936547585587996531084,41657524977319446616675792362226858838780171884941,1414231471828746273086999947595935344690997906328579866013397319366986413550023704566208365096890872294106599467961649322859159460238,21073691127129863037735018184600607694840609817974874302384469238355753541248440468571785498110945553680543603805094997498255,19983776343622017019636671540078572498660530576,13448069267133112844951394719167086829281106557064170181308091464553329317547892305014533964934745380958523887371947576899873492011424147,163706025371154781616953599482190788302644208736660,3000315644748718280170608295619809542408687977463380392184453205831138720502847844996488048242051840528697059939691811376431676627349,3044563959822368173506507178820544995244612103238164822137116994046483198237003540690011958812071413286732867989619110361250786285974,154937015416500935859068806712253161830527730719128,1287202963437332084736957993318950218541094544068843929,978838179326641610348680620887824446080858171153364133076054311020460243976832148631137161291207276599708,951961242420507959821991313521003114743398425186548338657254441808894741522670217286566631371947991210397,41945072953197184699051416328706462,44866938387828230500183354170775967,314022468434725911438180850280668604155855494440452442765610903092668801957495801692822824615923230252895941836249504,4199335635830786269336103492001,3044678359854651317923863051075943889919945189751790769669740120488556583921584665922022607272468072426602303989833511057018849434018,1269252069309309763796052773776183699364047160143354275,24941067958864839996660148669518551572175332141198438841368039329091982482613690002211388845240747116719771629107391962546020093761001892,2989209808131270643389437257821858554780069,3044757559648160140028006153635323671896410732177650041991500934323836897436774294954848263008642435187102339523004562524206979455398,5578428951414004773231665221858170817899451469722944532582338732478797485846237002461070955047260268859445048335476562345,388070205934956382462777778,200727545039833596032168960623320177075,45110475893359664259779680321903028,34401264581377316174745946485430709,1269252068551100783196499670836183197638786271361997240,38332820853851932243760090756994246011961485983859119796865275906334487283501522918544138396556822575442737338818,24214229234569233267514989086141186807236374601123670323683675171172168530783297647397395022116334933954210810110939571262418192609417668,314022468434755028940882679774601645280174221279530450311342998270162883376710026578853794220894660146175659233876421,10385623761770341198625959405951431,38095922673599492881017291912769718424927552074995367818832325885966485933464490729346767112868834569309005438836536942631384,4679299420636222197724618814355783342529768615733078599337317781402195327950514229841564935309150132002462169,314022468434755028940882679772611441641779316905785597461691787459880366683057471646471760472721505680989374772255194,3000299398637229291019837706008115695397501761912941033389847703799914638565293887553209606528717141561971567945771109882483066378718,5457334272644284512171353817362206394828643056919373483505077503793931815633943045296066590996011675286080983369091488223,12721091906644949310703806373912115107769420585255453495482611396628309787492201706409158545766640988537756234768968947223375873310824928,314022468434755028940882663481298016856355779201031101457936987838881801254858989311813139723754436384592860670958049,314022468434755028940882712376130056221773873997993805058989761974918713949461821740789961381277196757931161532078562,314022468434755028940882712373144234776115093058175265252981767912244846301087233760493794869413804625770716919339491,38332820853851932243760090756629995594669161783061720689335866111339036001179246758309423569730778021966760745444,38013290677500711952932213923030700429856388847135864241534960900776898337981593919639230405889414959575588037145995019131365,311404877230085832318585835078147035488037321061366125047074652492742316053237985254808102950524693112099102379072779627301804518,314022468434755028940882704222017664962883268678011802111869385338181339724011442793342205049656040332844809664436711,314022468434755031675046254961461469237427743009149764260789973473669469959706761596632523519935445488782059646327272,314022468434755031128233573767698145340358625122566749314192428520563180907735823140066364342490928715507374869289449,38332820853851932243760077327202577142003864500088672100138531710905821223038595610085761959264564275518950709738,38332820853851932577528444432250089472200789395542162265923488435862634935738498594276123782324281010708424006123,38332820853851932577552888863966103305236010743803074803856106056586626170746132279668376357921441051182624774636,314022468434755028940882630883748009614113246463089075636615922224638918700587456379100975967570311360908426370718189,314022468434755029487795530177454898392105942607217634411326900900256121232341459751798596366773203271243815872207342,314022468434755029487795530183422777229023382313082221389088750981461595041909632361084164089491117235394216378604015,33055370911573847460792849112150690541051763547943961889827150034276439586448731424270202950251973888753727470784077585553904,311404877230085832318585835078146801864458251151244321811428472491468662307471455232816174079153480340677954078494696066076744177,308697191981920974057205398020732889396949061977936549368490905557541146140482996492685143463210732536176143258309344381722794482,4035079456979229426366314588885582341254828003552621307034561783248240348903838765749421707202110213782497889352671140339,308697191981920974057205398020732956166917279362666311081477869717480678618980732707574761398835033077316689994881407072939907572,4035079456979229426366314588910026773092288280603335611133807689652133455714680636346433484411286137177878610090062354933,95758314562000616771694002967995908073321260063970811318327341330597401943553034358976543920899497697299402537898695396118405519130527331912540431161846,4035079456979229426366314588910026773092288285126795475173969124529490125397390865313888516656995166129845473413385263607,20899153261574190483171975018412796613670389316948253644281417745951463384839088671870727471099548510408130033642288473310782365099989496,33055370911573847460792849111516544943837964833624069986877904504105392237446888542348857051310581392454433750992733146814969,311404877230085832318567487089219114915949905049804216004611989177558584833489189561751778392407830337380366985115036488940231162,311404877230085832318585835078147035483963249108697152874537761115923559731135048467476230449252412213390339779546106214935009787,312758719854168261449276053606854058467313462208645728620398095454763119380405752167167002623850191255973015573901489074740500988,20899153261574190483171975469369668484102210215914301362158960393135257815063196345650395426713872098430366935601616460036135358216378877,311404877230085832318585835078147035488039807677548173980285429392464518256190045240477305411210441897104417117122783250739206654,201349228470869602608896450053729870137256939024347165982830751573041806911152331704166081084219281624794249974789173158765640112717628021247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 71891727170115402556979038157670304091327397792752443848746925664244186500026357547971111343744432324771035147182180059528585932105759787985157417063044032432909779717072648427273528458603910107633224838707757334462327392724838828293662165510813573033755516442328481466818602258131483075264761196313467550078274950694600116087912250394124436786050701409719510065400461499189846929629900787795100781690090437889946657526076544853914073789574409881658875585541968153762450445114811371973065527653523036366506723331233325765340670387934152044877430349226878785415469286293027399042822004358491320690229623147131231336335095413595555384269941692165372316383470201039870021921629802155220899849588289923045738459646955410476632031638598355005748453614685395242170222390375322111153937661862154845359786892502308150038487252740423281018701411011775182984159934134610042649449910552446114256780986516087902465843301296619606340332271691303888273441476442791577050515914859447169000115656825601455850956872239882047757661207054234829352630235585703312773132636722420080748723491351889273705191335538806873384828804347131771172273617193378899641572968870551958974872639629842976053320195167340756770200051404300523167740199127248362434184510427142050943684196414866774394436405409392348929275054742582911264817098229614470273266777271010247181286117606755646645187154303490437758235315748254385623515445258043455576877114179153766115955575511376073917170436440338827674624008256159623256818658954204212564553597547735272015649086046918946287358989235462107078012921191649302168241793859826631613409338001088470752119305552266990262093272844467163035972593203770619751527326549935396634026020753448970419425421948405085540345045823783083653873292428820844362828893287828172479412380083449852851434608130115273908192937086280700594271740219441833056102443372967950201473981104863910781421883051043076076780629819684537934241844326151207427906154388739937921757043267708377284576402904709283358376225914641289720102105789089017765727981641171184310750138734052837581432544855963851707980213493446525493626525379967029037654339815068974109366335424617937127814510542293806561861522156855419593787250409366156088017351193271035925278711457818442749720565456429564287205054604718907447573338557382043865761771547779291432696846740965582636939792057776316405838168753439194547650917165872870509482619563704501406343741779636590622343181343266098365260203278742036139235649895581487510548982545212395788639717501968262266430564700498843449526852381272375130856645027367030747766999557584376377646632921802107783388541779664795968050677572106742448000508171900274810096546956648968870964869509979546913122452463030484498400752658029413712684814616792976037931699296526525461571998831448353394115702940908850065622201708503764016581362491640982165874638768022997912426299787154446540939590217732299061345915895342600198835922083783914549065826135365438565580803594477405805339732437387606201705289933222901374596707990983381895485086515047156645359694198484894369577234367080179245577317418405120476753769771168245876275467657951231360060889395489546417893517509547406698325085435316487332591927854582762758014508432548686566887506436079553294734770872234005473428262047757216264232620915276739148806758602480901083934569667993124602356924988793728743284349738796640472742805050789673599408497697729335503799831490258189986010766761315652429404378223695761238598621089543238722782740)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34401264526974473574346326309706242,371650874001753928632502449965146531072928027822016252407741994394364599552324400157248857521583777764161404073663574483297999382,36997412991305459100454209546623512,24015403004543193477223899436587546,60668532072385669860122312584503814840510898967031093661899302,24214229234569233267514989086141186807236374601123670323683675171172168530785306369004554535178027368967313607668052885797391761563294247,5279133648366686291943709841962,4565910936123561205517355424310,303082807224774321836418643356385810999,36997412993723310739679069849524793,4437085405367838472092169280061,244597423605431251003613896115611933246,12721091906644949310703806373912115107769420585255453495482611396628309787492201706409158546168054402111307451316611876131046380418472533,334986226650931673685770582966497188438,9990516127854380372166286139827345217684852602175124529839404550127422279345907590925185874802336902950786050052401499476068044416061971962150361688,3044662113743162328773092332954406948897390954916588858886789197318864564491423144059282168163775201502113655389573161766967681587879,168454522594313792959596115692989394143601655651006,334986226650931677965757549813882952400,4650381185742125613746631211010519810279629548263221356283855281538273985018779253331745290173372556882328528772409694961,334986226591489999765774803113902611225,306407824741555986698325698017855544091,25962722369331634455210688206871324,34238985495091836323404952289516317,69296079661579811777848960146486955439034667691590346293121456047871420422380916186919301382279680514331108285223,334986145461851585159093107324897467196,69296079661579811777848960146487014740867951124687490694049565330707817166928252844737909934520445571500144171881,69296079661579811777848960146486955439034667691590346293121456047871420422380916186919292919061073448978503277511,1405491471623437570164920465346897478642379193665070306541026666736522813582257381216657807872036602858126970957689499232364865547950508063431640,6214873303682352188889233584305493894067250977766714617889220045839328,8458994099313941802205669440469666926000918680496444273461514472723455146028096727948025294726415296202120183,4650381185742125613746904617351113708184284832748473815896539253150414832924126095865837638319146910425984483926737001466,168446627803842444201228171687698584131825333017599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 379491146550944373039469234604384483101808614664407738637328016797485393474392868423915771338988791102754440848268224200413999475902431369426601666720436243795681658696765308695938563792135227163841488844619604471598498119789743796066553153985544989692879567693902170403000428250495476868268156593261178756474139781311258057027698390068981183642923811239817052801228031600088057986302328219255921585182227329949322341490361175311039234370619447020381822014783616461285573080561382312334816375720397079432141847658182269426389411847344281065266880764411534060474682177619355355324616669711976445270678321353912945045181516667623341992555571820545677227419250341964462835781878492818004940429754514251401391225176242728800099925249161998658737566897376592781640213737971086979681945213979686187640408607809670330287081124878290613764522992896814908170624695283174650462748825348865150690996660288296744243932815034815971729451027812013619694543905667718585306839590561436429781241830491268902264706693135743862490778730377813940180292255158485143091307813509436651965513175045259350649910784324312419643909176237510164445007659663275264589826551087910310987586678277028766113883597449211502803613114649388451543008512175801937189676266551643606445890442689709412077127677704263502330952662573504139738056253071031093221397990581960487030239348908719279530017694641348342796455383147846558222753448862438016508975175618924367572259833904845398034704738291142562343729509631130555559887208788512374654095016043617427129444044090421814380378266872509339847040321318839754596515359673103559949393941604545583030799715805969843093506835411883448451328626018763494613993321323978139469315988439411456818532708673427439806612015837891305923813077322872415453405380587497048724234558573195002406885477197235219161313114973092301639685166054688245962633006495714370738096712094385277743425010100290306073766790401805034869243291505496489717181309409698227250524360823469277869706546867081884935470797737899947433047412649935588267855817140740040906899343523658613907641067727017564535066901410092417809364830509011531450659926827274770968903710863250593589519226454079662703718755432726749869027168499765169673482159140241499187248456735787325294937855363457292774428217068797478494959893994306642948199933917437485077733718048658910122635352972587845294928638698832873411844306150371840346602412778453910567937647441578668883851531564588259723617266008968756286920842036351242115836876534304824555664110275384650696219400303274153206506330262606623212501184550548360515587141451207019525841893091879830507659504400684260933854559857736892545514071819879849636547335028863166018663838391765770774694792186940086133621619123509080396633556009488370506753821885516652379685176360598959386495134306675689730799373783242778777900664677472186956886481609577164639365423544938212776757135465646944596410562113411396098090178)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37682762693105587653467455813077745284231092360992790170238502903496196730926640108240384897002127348170680962510598097181890,24578763241072949537218804938199447038239372435418446614399721300719999091047094527258324450495353278379642068867887790677396932037549252,21073691127131215963432671924308507684841017624906470107785697554103899513755913421576779449901551643097059388775217328397510,371650874001753928632502449968428041317928937890568920272845065185615434433721766869887794100394349954135288760664086090493304008,270789598507612958398815019926738456912296046984756935801464093968861322583295455614168767643011281746714019871287740636514589898,30912175009865967177052306467855563,3000201244716435133291228868615704570944839693640563689773853446713419295763924716606389575907947218920407303504250042653220733557971,2572472061417513197083711146365639723119576689694132667655172498565341893691534690850805605786080839093345707151916637396,21073691127132268275648382390164365251912311216817413442428914752186209570326320925377187066053279038578399542607152072989909,21073691127132268275648382390564887265579197871099515233683966686212149285888917310977265001205337489737866805776931665059030,21073691127132268275648382390331263686509287749296279587503965412558403519358895319048393629992566068589566227693370439998679,11689247306767541691673422095855829964706017527141107657047897362215214969037277037879825656868689145153852913072186144259023359005936211075696532696,2539938075492379878915541632666251003200197187859411188574519508083851578898376242734763078846000536207537462135857721662568277318873,21073691127132268257300393462644315178163186309190472771020651502480929537093224254652706884342562771002472848033793303485658,2539938075492379878915992589538121435021096153907129066117166691878281803006050022402718693169588558444439421463844447015561393708252,21073691127132268275648382390564887268065814053148448444460866408414352237948902980179725686954122495052604855780555102461149,3083381335540059591392910684315643835907092673153071525958294005756805819129750395045896103418040431651040740041738747343514015735007,21073691127132268110509761437787878451003524394292231530670325256301106520364871334232330538796418631879585942969632281435362,21073691127132268275648382390164365254398927398866346653205814474388412522386306594579647751802064043893137592610775510392036,312758719854168261449276053606853958346999702249183435245931065349340532588089099737028414228429895336039286171491169254624042215,24760944247563826144474558986460124770746626887064223515557443305730836520621532701332178863859397994320487514499206577084166108375784681,334986226650931677817625082695322967275,1552867664385369788904273239002943738741384348786066100522779711502479222105981680553528345138721331512368017330081038545872771718380,14767376976243259226904709573680367,379773929746248502213969782890051009509985026630990169190412783658207660031633895289680264875057755399887182874957822993409088760,18824324472458768444223765541559549,172635677713467540361295954499360915940762695911507813661292204217102862079159416757520166651292403687169308559020969310292122881,3111108032481267730136840461435297869605424158748077303630270348173727418339963380015656836954586314009696250657848054367894823345415,1644360049777642926700869471311629218848010,44715231907040337173771,63885037550868899486758152325399798010474753567700836149565446943752919256876394766543658539190087160518487940365,44866968127402802724241891506887950,102283123983,1552867664385369788904273239002943738741384348786066100522779711502479222105957154638563784409609244997640537577247890209218138053905,17201266187924727652883608269266196,189559041062667210559603666870476530608079144138924084536472132751767483167225109109916708237130318566173810933810151017244892439,2572472061417329719434997035237558147690652328307538975742458234140096919334897446905641036917259651971578013572158037274,45600675622578395651359,303081509101040876746742897576557944101,366249468353115024434741872535850097366070608765476015141899383520280719331156682260927480158840498168321292824376538462786002215,307070978049389141609337979003818417454,289791500822561956476607513468725763375,217312814856357007738000879162924389944234886348496467246918827772568135906496393521465049525164716188419845166654490714122067255,350923493178663382704348382329758358844,47371563053654512606530,5648985630783547294901810984286765929083990073832011961721473791967001885768341639627392007313782687118821542376018910532,350926332983410195683655685715863608646,2941454345225658593522458631496,34401432907372293297381548335832393,904041075565377921905630841241999991822377204750490959,35121170814043374185726951605144990548065687830318400836823860777162001332605085371981716851724421188688018713120092589235538,14767376979867085314798589668498772,2534392736104138239344530311133536459290645247069907455994810595405886186316393250423342160484925281765438878777876111427468198518101,249064842547031804167069014,5568290322093331365636139030684514986520597343835923652734840453754119157742069146030483888367730330138913170649518284119,1292693916582723001701830026639904162013174684820293248567827607080683641258135505728302512380492943482403084846588583514200690395502618802756952,312758719854168261449147617684358614462663256238508811751713487815369695637476447192161334942789236106721094534927322036293442905,2559092895774950282676811601359358165785946,7449854708278310337096908064322607177894287711194982676359194507291695993372587252392744815139257496037858651,388071239078751689385287005,4199393665450719392253900004703,1552867664385369788904273239002943738741384348786066100522779711502479222105981674567217638631343643164072834982122241938702410554722,10544670890026644486063456305069297217612086030035573775715,354249403002612062446896464730129767781,44866799730080611750315052947905894,2539938075492379878915541540926306363597336725913191558539975086998163252901235493733490257355824079870465023800913082320207692799336,271466519819654171761632867658187466933023319653683098717707557692162651965723262418865981088540852931039211227533307346856025451,3773497558581160744200061099372,1005715116232775260875369928254645777418317917120179927494854180232025746430994079975707691210466561990001,36348613619248819002176310619413875,12721091906644949310703806373912115107769420585255453495482611396628309787492201878054646895667967124799354467717254036031182563929333110,1637183746842202618587773384722212746127250540454647682490967317955906386872315659288389145284053383347508363699992562700675232489013600053206391,16713943590071195630857140886216056,201349228237962640452064347558493638484863560299814636659830605245411170849423112457677169036700233137398356087764849721745270116110196383100,21261446917118330274658361117275140302188097892668535680249260537949798315481075967445967009560481921257709774946953058983585253609807230,25111423198109535113332885581654124277511383157483258131881345,2572472061417513217242234178486858007875674241238552892217756841962477028402404166757792867778275568307169367214436490627,11689247306767541691668682241766208545698606280212631549319085853862761303593558743030913297746906232171986488738409685167123770225682645144219786631,1529978646076055321957495859084146369469834,2416733410593332912086616513933,552514816676287322310942094,36997581370494353021875997641022864,28559851265248772581945684219927953,1552867664385369788904273239002943738741384348786066100522779711502479222105981653614399236592780078382727960364764294446010914151826,3044563959822368173506958521015863860722949668939057705826178838238976506952628365062697451208086964135358861594774368643999443557779,41731740593784998152148500302056707549325451946223827634498662095380914878073187982842020775609332188472257539178014376566164,11585384217221089529655110790117616220222700749382085435614910922695313250841789897317790849324412249033751074744474318908039606938213781,110356576607101797107680383093341082296983585299862,172635677713452764608972277449419779778468557373620516115529311990612585887155145340536709088968508529687155259391722163196239255,1680410470314927272444880291473525589099460454253353662980621772210751802265040432274238059224569838138592817330262915279968297655704,2572472061417513197083711146361562666377504914972580103996774086222357265233327317837376190988420808241578775304774720922,20690355645787014686121191260036508,1862167348761360615526361766260890915249565,2297891165050778758643886169504,4179560028158991884237173530017,8032388858218151860399957738626467,371650874001753927429993585702116697853856618806618018844927399736356081145681552786651946907201207233330497368728783686125854116,343615579006593158382684746884321713573,13311913300521212100066828456290985494490481286839194738138511245986773225614672980301512554076227596029394798676197380548739185636427447984011189672,303081428020920063711476432574995504553,1644360053834075383029894745736218262576555,21073691127132268257300393462410691596109336768928517271908356739946258729960465357939749208487007488495215287875031825227181,11585384217220924134520720021935577374380743618040044087383510591515680459559316921057961600984240384407597274727890971700642324332780974,200727544861498903604052904536343158192,15578673360393458889242213577301427,63579335717406743266675053165328803386976068804020,11585384217221089529658804728198528200734506866572675947680320571751156953999663327333548915859937297236473609548211358150899198983249334,21073701216509832480248086168500793706229820358421857922888405043509694372983214326705449014653232733840661397749043520708023,372204042496676520563914927684375879096,24015393153007870083274670648597946,1666189296538460370063398025152922038410683,285804709479109633116561196507926568380,41657524960963959850114272443703956408225908235709,469325453480034518664510641216301806194199513896802068980745333711696122745614596472949772478954895348649953132413842137317593227714018798477192161789058497,285804709201811064316636008327815830978,14318020388172696730525442357800960131483147719,2528847396715896619476626620585844650325731024488377037073057494476442589612074036220978033246436089513842554870191240643301620161992,3022382602269401664480832756668212649828068557841639914489680354523386981848187855484697460236173079194046621376093699029165221715401,220050178064534994609282523,2572472061417513210522999951847508563776288553478112903598724250303616810478115490788589666105061498580829217342833663464,172635677713467540361295907456518272207532517760979973604159018971029840449970303736416427671077913738282107133832766527327280623,52380618858667813399171840818783832736644860163877550695001556945078808870966857358520610523227277672860082971804657470154443958669275202036296447008255]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11463294917656841439661973107024880372932062725522781681165682321164567670599518462983021794475504431695123756241580155885888134133640907321011107173857349597657610328534212058615044463907824206235198744454078035975834532614393292200296706095358376728254581196097259909825229517472722880371687743704804888806372470747318422384340438016160441083092573655557615256472384951927017029385178757087290028317671598566582643232873480830577519122510494373662661725915643121610267529326712974549494247437087404470601369293295819458658676255627792989692490368708426233523175760586339624315346515600004325578689918057668088751043927100876506264034025500058044341003732813922209760189735069064218689715954984716275447165633667403002781136062896907548535888387128576305389486912445639325488375007098965269846161045082292000982239838929520981616689891050184462856936813146695567879540020192540150643954151779991318451951423265087703906478818196639574557599301634601076293193582562041467219644852099857285646087481005155100612117610308913953090431524323946329627952330812487267039615048808568488741493715536828554844329099431882310436064432031044115859506299203177049009263574164189236685658069960374184837830449700656893471525490512013953015155682847110468733929041905174542048803110751082120328881309073063255484788631509180304758085082022245161847265711531204064912551816611906900717350595023760721029038484144887400423208496977335579451403000627935594005697866117894972976125732266872577812466122634859247031961161749974899896711634187180070164392373595066329631190702210473177847128722737865368454420300534432434733182394197000642735305245027633679185148543819177069823186439917795046993511807705183115054288922542269873343672335023773186996156596751949861265457119984810786846781289811297330547132195781868951417709193062814452435199189446752458454665145689624096163181052405107978096161411081102417465548998089168367797138044621805307048866104860603831836851944242606821929703412422929839230053433865749183634590863660689994888677055980860213653253472615438200708814034982381352117727481740856754720830760222667908034643653936484068833586923687439001391638259409252337430093996693304599131519592917791789818250119748797981579198715647295809006160286271936028299677399500815036966896171986355309456487052598376465581985059276731913770020162852549064322486292860452727341495993463188171118143255883605287658636144301071538633921963455766054968847999276624927958817381237201752384469875934787017499397493328942689075830807049838982664010361528726106770306201468214346978334149067812988032136706739877300260122779546721112081634958936904656782015632770111209223721795350660457101881507041741925758761195316457518453113481021441603675337133551293305151406038474649381905808204407554131409748625300470518054776572751430546868048061538644400983910800231843541176308060662077651411932061514751949141091609503124314348395610718035675762951235961594023251728144676484417369887108754264493933483344348602292959948051981122789154589838302712600213717691005311112929647886135305782068450784906479733937071488930104357316554388007284106356049918174010833321357676371898362192533850374066966962785422186388831686044580082053236073522868986743558079325360458044900192970152093945873348856498088257528336235816888134690430366883959316591213111879434110576920918190339143577656846750892701526830276154207793128)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [314022468434755028940882553464941928001662612472019086896690745120719002481339635084141700117196958644418902872923850,25962722369331634527283676212895435,308697191981920974057205398020732989492820380485731820159255504237052187341339911489283386368138668901830957284690304815639666381,371662855681538370211559120433713090610210673458135044249568992315490575214360791893376386078986207903688899748157646818957696722,289791906777763158809924318839562706644,3211666673355196745085684786210872366706302678,36348613611995264138558119378984664,1552867664385369788904273239002943738741384348786066100522779711502479222105981653614399236592780078382817098093550141518645817351898,2177945404801413604465975783455018405338843,285804709439495551859429021114084826846,3763492480381030438511077400289,28502225811452361162832354720013255841776448675555,334986226650931677818183599426451021540,4437086614293820216304707608295,1414231471828746273086999947595930149336307611193687504727162180316415174212840156596554035798358774985598356843119502794864873021160,11538760123941728512649527612520619402299983891223706722619731201844878241355114632049614070633965178117427241375892585468415938098073493095965630186,8386743555976108187566702747909014020436760605295679053547,93298001457369586865202646629958871988893603410851903800728177990021721172650098413290669300014578508843004838379956186463216485394013297696713193135854,24015016766041863045010915011600111,289791500535351403258168309819045748465,24015403000916268444427422236155634,206045106079863439670147307086117805811,265862394982954168886102676221156925172,4035079456979229426366314588910026773092288280603335611133807689652133455714680636346433484411286137177878610090062356213,285804709508816567281951479211538980598,34401432941222658986463332766326519,334986145461851585454241032296264900344,18032255957216191292787578984677162781435333805673644965421955954763004558370756730645,2941483367563356061683125034777,889012816660039536006311880263509061962860440328445731,2941496665747119588027217125157,59660640207495527456470687114188113810496836462630271270887211,30830530399281401442425111318011692,3066773748400988602549491136813534592193747207995059613784505311123387268246600383069946332566495910352719567095323738474838635945794,108522206243236855642816376481875316316218940890954,1647138433985477494129939321263808584658223209348843886314276205871294034394817049068425271522507867225889367055077233323896954003354,64786877902654051446226982598828193147737829381318672182235380584026628900981966984626319646436650015035924520930,685885816132704189446415884463069648546039283262557391677308784577324736752768333712979371066005295237659589886451689,270793069091799225527453797109744447003312787942386665573876019688577777800771877324234159685947376794529910401660505141285068783,18218042666092633171886557874514453613082051583059408902806969142248337386466179938172955340525605389144508578512572235836328041037012984,205433652999538822758746612601914273133464084632550574811869185210424594862070892184301705902054686797658347519202807359741770348937456230397,7418052037524618767218372886703789134026573182332239617134535441193617159731901188531589345843015661386091823412635606321112719794555233755711250431]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38103536360878503960995645752552885327630472250268396174509505049070304918846953251858427114267774933227573443274405695883696104757381063926545798536063603557135129045511827157474238142865430177085198929529051512154608819448422035476405370380126757154938988487469686363191387611830839675356892625098036497500138491096113213365414975116086277020076578168151262501092189944392793374159090491114329611919730045618109929206475361858059271440659354300620523298494636546559536629469799938735871632993860399848624847510033686128847278447853236890798006460634807485248987207587526245039867493534166885969792651955734738989088664576480322043528173999310700648399722652074925395323872659263687147115485755271632838804569064298937259893234830439290603622418266568079544889209459390438029732032912646756335693866903032692406712367554297439242453704411728796598723937881754133551987276130758602361591376055438655864940981599397725977805415450874867111831031973547642561567366866049678009468472896000568751397603927559517153387636652539935672599398137003206360601190527204601649770124265868139920656859564357553104973922976929888403200841202121840265229009201782120309477674104759149284954339168520457222493524000638582156636438635753306643221541237310319339211873487236269066697655526487047447703773008168729822839566887001806890508398016838437743968191848270717149193556287118036351018559761373389481384454235217905146103559922935967435565155892172005438966308433822497552394142349348150569968706777287311260276874939965206318421861161889175448264004628706440377684548658339896105611257707251095540016153906394513595839965216804475679205058915295873880950915374860978960409450536609991490962780527029056623013670900486167034357980970413081297965816660505932404620794670160683194229639108650039626750407572438223523705020791578054036129881775102262931402223523478227590727823208548503295081602421829041364792232633415602222250290124784047304131781962014457147557502821017164235701753971867345408280716794485465884161618748302578356549223047524053169758303334728028062647867994734487416672480224321991723126663512492531109012057928083432651649373663630913938325601064389406642921668709587603521845195681666878315498022728419275665900487498814806853006078276850816746827404013806039442264705703112853891922762936302759496277160012990695948200993352976859361497720190753218925777072521843694611195606683367188246671601441548629895652884461703594495324626420163928715834829038628002236441380860996607907375844291803391366345354790375042712106594512636852869289024692381793721672433418686017428930870808936968606857605986425516902365357127906731532436092193400451126433129759028523127856692884160634629611477138639680502429641471672294407342495858416124186426753190979280488186766576424959144791342740389891074273707526095854628959538963192395060946723174885121302029141656945513932767709075365052967698503469646707724744043451762374560)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [777481973821225459082723332822059932693850396430780492604629101182164447589867135963765495960782785307296742247615172955957456101039777243046000,365738202831140112121208601006785118205538333968372707596931444302829390658510764423215780434223303504497241156067605,24544275313399396749286939520961765022278726951638575335666082875488923126194610369106438423720852833762560402567916752576880,252563705030939839641123597313348870513,24544275313399396749286939520961765022278726914582392129449085337286446528143433213846329470448813846921598637149289688703430,24544275313399396749286939520961765022278726914582392129449085337286446528143433213846330799839108536046126052277645673079268,350163961448797839416176150879639669683492933398954349652208876538787699188771264943758930036584905894282711750236634246318763654891680432356160767518011318248314872319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11226095050156638021418319543855800608566228925580647438673421715270196893502042768713284356500559926621064642332600507133129829243979903079390532801789049005508753428821682884138147625948080770491636438451306843891045357873617129871148268089987878904783444690280529391429345714890331431291819401983504763155939247154650292500753043715942252802603257617693678775355617852792641984270856245510476843954736778444412202788453065562121674701620299893961672502227253030458334523546724035008475502683847244265344828003837273924422476785685496734812194024216362291634791257185992660594298142133760839213146124975216519321765171045320907429029154282372993551087797758761050703114691730422157252145690231811012768114513397432520483340407156011787656991806350201161114728639298922660034510545512441262887859486146067909299566511288510058238323891427568307917741283087117284645028928187827884137880835456403943438659022023397114137957417374081513201958455585424085615474247246904847026864349229427044215482572621128865547763959661815181639809446129590370967794613137874683313867766774910813228658915684893815480214321355585597189863341551722260096088036744868213607423077203440059463653563830141726574346281578847908328756088260307816209541402756617064778952484059692897684001138106876069176859612110390257251963597418804862180277583310733755942418881566489526240762035832379234629576232039898112574315274118789987928968102388113303700486861504750492714363273231822882909618917314126707496214074925187862361187957981782868759089543362912469206953400514156955471407950693504751359006575895834851141335363239251244060216831300686613703225591075350289963562866646748810257540779917430273663680923853286798231950829314183333706353608942840407087207296067645025791040704149615799490557472713194520959497421233623869343719998554242645483662210084119407941897951322001084798288997197204588500826950127246713968731264538341804686357108874022898779704097089303860665864080455409297880471944541638527837525989171189038847180797041935693868692182725236250305801890199311587454137895863996380506701049434328922311135993416464113397572342588685667189552156543558110938699711780035839793182837378129888465788317426522331720950524176387428155514169874964639443075763167032424280875256602599990004041488417492488466247733418375409866241326558923148808856878104604261713853208432623025110672825088249085834691762661602208729390405951903165778477423499614098289532271527760002289291950588611181608154747394962869884227529922028907546694640553464062719323706088523357696685038947796347345389835765251507158314067126883088926351431112661730673267796832184521671555272352166471330487749671613426964551412101370578841384334937381722628283711848605209309350349850782069624704698770687739530906071720301436763752)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [523346227616718024595189121430823509231367308225730412772029598479986005618619171268853542617532075990538278060270119,5516518345920857878089835913771,204715715834672573900997509266607874604,16714607192427304960334382330847796,353595011656118440685056017081438380597,3111206186402061885402974273373839043534959244927973696396666887024499490877518912474808582772882724685867216384227252755642032693817,1552867664385369788904273239002943738741384348786066100522779711502479222105981674567217638631343643163953986693426599453987673580090,23139531379720118476514119491024967115244036149771006413143570892549741597559101109804030843048962436992001359506484391682621,21073691127132268110509751320418068478953439405373343177630170690859089303357075788159283747744037702747324917895033729950271,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600852463513323402847678906327736661043159616,172635677713467540361295882816864816979586575608818427311146358291289734586099437702105096005519996474235679120177048968105140801,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600852463513323402850098086294673213259620930,21073691127132268110509751320418068478953439405373343177630170690859089303357075788159283747744037702745996590187739862901315,172635677713467540361295882816864816979586575608818427311146358291289734586099437702105134118474644163392722260612798140024726084,21073691127132268110509751320418068478953439405373343177630170689854703928967216516364809782597881036019035441345448271520325,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600852468165783686991840889412402186547208774,21073691127132268110509751320418068478953439405373343177630170690658222047824702003716538487012728379286150951642758973071943,21073691127132268110509751320418068478953439405373343177630170690859089303357075788159283083779136347191346224876363393901128,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600847018995452667832263492334017752751776329,21073691127132268110509751320418068478953439405373343177630170690859089303357075788159283083130039796989580974618109179699786,172635677713467540361295882816864816979586575608818427311146358291289734586099437702060489070605064473119271013547512096490627659,172635677713467540361295882816864816979586575608818427311146358291289734586099437701971291534328812735375584183016721957144076876,172635677713467540361295882816864816979586575608818427311146358291289734586099437702105096005519996474224798492652612125374653005,172635677713467540361295882816864816979586575608818427311146358291289734586099437702060494515122935208134686427541231004513575502,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600847018330838669928924928357677380686422607,1552867664385369788904273239002943738741384348786066100522779711502487450030723479999526730119418084417237656023285129483361882055248,172635677713467540361295882816864816979586575608818427311146358291289734586099437702105090561002125719402342450092808819234153041,112398296289701140768433165187138548426111663453669610017324784695282563409277840247821712246648657755728983452892660667986018377960142250578,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600852463513323402836798278803299818312671827,172635677713467540361295882816864816979586575608818427311146358297872155015779958814445883280955972897864943040694156797694550613,172635677713467540361295882816864816979586575608818427311146358291289734586099437702506547532048195379940365189520468647132373590,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600836129959711197790552036822143094243828311,172635677713467540361295882816864816979586575608818427311146358299517659573101164856600836129295097199898094100370239564103656024,40891804034951787901631410705539675,189559041062667210559603666870476530632525068249739377686859652491978874070637888628497206397926490486448586540063273903250842208,2562119433045346397792469431147347627012249221427993439615514961900702840036889285311572057894238532712904237372681042768072775148129,25962752060549764136460023461880420,206050380169896251046865063062107103845,3169277632975053031883506983528,3169263123504034410500541162089,289786957275600183954854856262444294762,25962603507745050016921226989838955,2482854357028789677329333220856673905943149,308697191981920974057205398020732889396949062949337708008350062342694880984204224890885912799980661238187673982226499855299224174,980516218044207988565208048239,310051034606003403187803876604800075888103649840722015762862171487208642702753401477248324432224374915747671266199951287800406702,34888101789465955160890588653888175,285804709201811064169026026941120455344,172635677713470004038940423290518817057654737694541925396678656227698094436480629734938821204134880564551955226994223378180711089,189559041062667210559603666870476530608079144138924084536472132751767483167225109109916708237130318655311539129325366903432127154,112398296289701140768433165187138548426111663453669610017324784695282563409277840247821712246648390097784610696255761065886106043210493174451,3479275611749555806009808925782865945187951285,198362965889591158927482790593668602324880380732405107291616667002242956770875729228154836185347546287948528016507392566897297853881283355318,1624989416567530773933939020543333190245420078959862638932923736082369778517416135290711981698758251468431982260196851098930150991326391002309303,1263271719916741504847717972698755879936696,57290704770512026204163896632849341576440370348730721311126139369103530608595531796014376523309923748614496231984111589028026517054491141441222646801081,40891873363220765341768491141440188,233962301564951795799655930492403622599,67492398958009507858829839048820603746239732483490973172359991044755510595843425121584198144894068062051205489541,67492398958009507324727133309519207950520295551634009147178092929961745125226778799193986615422972075165603701644,3105562693093026115195390164389118028760380760033845076058040761076995310908752664295847380247637991746571772930768031511043708658573,67492398958009507858829839048152744602010143494028756632418256581734683891092896902339174506891080077256708694993,1414231471828726090639735872035756580696773227387440556532910967122245505729326593658933325161214342682896974227135075655461372011474,167110763917964518124978602286117458922122806841112194725779418024955720096694582502160524616636569495989162578437850993781165105851538711551]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 364983422697482561292403393007421390358097687468833480270112975867844171100516724353771310979861958020317049260745632760362021947876438872491921531224255087097153784231610611805515071703360788363459771135647915946331910200404707798734782415034846126673024934981148306468507543085056286042333026592782543974699175621382386036734189404877597820202982180717686678671038083730256486296453501757552299822693475234574202740282525852964664558072618016429098417238838412482310119947990477664080700112297655015605049913047459939318144875077747962053928575349985360951943919582167934780945975936256117639332027253717601444512258930465308693234326435384057670951716342388957143632686512421740950717100572331401880046991076128533093567036941133813740193956104462096270781761140894344354394906475281767787068161293929290558623315483051606329355179301930239402339263644588358840605569221754259813382249961088820222437504903937215085173753187249588187012221667264269710564775273714006088128964238308404636873609632750541397896718885837400657644331431615672238284653290776214908566412067055584269285789125198496344421555267838230987109174829044608278275928497384352985626337992149263167988904877856998801120276228669924537095923539060208166572184283700653514559376674986188638353827384136525549112163551430834713149350497416279326239200613240687195619162579684317490502745330572334300339959062119688950636931263267615327452890865798422371562521781691409041754894122869821325608471653162722888862454457481659400696671290721442306387219342446590998567112133495197105429129785181635868889779086311161995593192568919078147973413416294445616562153827201157656048877701503278937839945238131849369250780143399230258534415642116884987791151437065433714152068644182130692882516444890114692799815327059166044084000724860384391921918853844684740683922669304197720890615211643095050807410126977659461449377703875566581437249094172456421809156841541214769041045867073003081026074128791387198538869497580941782437574441250610125351112547816249321192264971864273428980437396983499210026579493579650375184282638199291121668607258203424103152361376592467633726975666017465670011287127049649737137606491345832338906696000549159847188065616588244121978777925967839989462049020989957156023446933085724451737625018807010666838296230247905108299652536890691412414586230023947843920255462508106725266291272559681479192499426403182769053009698774807479154087066134118700845868795535745292269772625677015853825246430375000039848912731732257620077564343580412441210297276359707447461539215278160636812569843853643428350839004593907899540607383274546939007505860386203349259077501643814663357043399401420253493929766635252413723560221906386075580254198384080790483363618348197310199702961742451487592511028272772749758976166769511981946653323159471118396329131327013385567707819121096948928873690186427577498828035564847014076447698939019771486128834949423918906882844815421910847172595932533635831002053835445656934224930853005667975372243651938281101735937960353251832509308802474993743126542727473572382609)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8238818232178895002298564336932708081300066344485932206105744211637534654674425891398824717576043404223161476,117291082251855400330199979598382235847565120021666,217312814856357007738000879171400921107108655810113796724166541948788173221314105109030441959822130277704290648817026443914618019,47373851183566570333476,1780226579303276607390454790867211229778267711473833585219042499927792762967038562200896965661096802402953470543552942300427771290917,1780226579303276607389703202145234213782374429406615966647509552713705053585270728794195154988630523156474420304925013989868555052339,5659153811608867962517821905263330597176851549167229023745242783203842798171066849885482213809061845992399055739817141559,5538110848573544122379888478833910987215587633026892644823038292639151903565530961358831182057689456400363965670922233180,3238213283663347478778550413821372691505630994643023180801732846858216599564715969556025273149603774522917632858470327703,395289707478435971530417881081892828559348138421221787660977184300587643349844168978305432729035733585117532118951324,287712631308643321329475187550714827671994814826832091329268232942173779743815259639572795492286369649507228908574947243406239141,21073691127132268110509751320418068478953439405373343177630170690859089303357075788159281753902044012073708070811049167791526,32453905637567647569104328710432173,3238213283663347478777183281867685320039484289093283612675207143642270259606893095134397499059150346946026493207235372540,217312814856357007738092625838282620822547916350380242778776711933818518296537444205858246606224739866019622688334255837184894463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12217335174053827032091975827785719559685634489857548804844743128881517328021536165746478139083011377078306707442624726428487535849915018620485581142918779069777281366370606273569345942636353427328038282474355345775388597013316542744971174340450296674147934263495473556458755432789136154104647919422480532867671664057035481123499101226971371923433234259342497904619740191000308163930857441104764597321080698343459900521197037065684269521432216801034934385611691997991242277689655706261076957141360438723606136007115427389411124709765444570983010933919127774436556391205949543557348578538590693595485498446905081734200660895910991723064750859260216267190067531476117989969568665736990340683351671989184486562538608109122767546280024005631987046281409726474473220038121960616223316112501943016276698664970959922332759526752908206483421652695756187835498815689601336688565101677967963801289729310861240371445148399481860586274242372383931405954336210066232440398100146257351172556934835274794800786368015877220099742772123149128067257961485528198633641840968001070678478874675318123989896533626888875160315308315607115620840338342535095416262095487698038504244175862684797604819591230570190838484948538624546455516476380888293822139168404242381898860282023934234888306160215055808202887865390684302400698761175388411647437237153328749606175138132096411966524483120859164122684253997529178267015344673262208338934225697774301348702134262273483933837779613837012727952507614328089129115346443423186028997097689615581564043593232973404624310528176010977614840873283791067965425530816339871578732422698890723205835550706869664963554087939468801591156365392347457253593365846283401920733729790488769820469643347316337219592429884568200502957079761845624774183445941253933495977178194767481079312543797481709172340658152775193924809015476979682827338081110971932794942490946880663980502251079661287646718192471843613761952755128717880683449500984832683689360822060051444021324860748569634782647468800342918466672208635825221474850441001094183726858865865490003527084928718820755908984517818248826250044029035444024609029323066076878686233683554629161786780928244191706019382900627581895400224069402369101976052042539441470866975606200222136021869209950309966064601487527950895743141188837563191820042175556949375850005904051561977105848018862829767256886451945423563888754721886298647956276642237125654253448234132967825334436062895985934164610945970145691313874729642195441971771631177620406963973192841427593486104147189065768414180382047847766060713018886239828372977398911389364430866343110202279067165073808237118474066817928729874700015677022230766349010508618456213988254847913146161489847908519658442633652130873090041228685314308221905012240184067682651036538787698029538805618494569036049020693400912)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [172635677713467540361295907458705990224300894976624463822250720150866437502777818554114644019172796276826634902009415449912125135,173312929573678060991761396263271186785849619566332362176096720719091408032117399920085241740767966522204030470862190610233796304,173312929573678060991761396263271186785848624555586881469220581282748583525477570989158895538268304767120056212283216942938040017,21073691127132268110509754328388555180147005482381986489724188556145164697898754433944306620213096831624484071611836594759378,2218309068226225565723723108710734335131177017525082821963952579460986000233692480403595476648266889538443817771206181456913792870099,21156363473349372679658373567293846040210412028098362146348920929528622553441901675313788566680867012137456428652972239595220,2572472061417513197083710245148321269381908982893952416602374111455371580795797869470876967548077453090077882718204569301,21156363473349372679658373567293837892066142439728583117090871097917729102889908191765530700162032027626406969377115137484502,21156363473349372679658373567293833818989261224639999510372396855170501874747884361452952306902927521975870362436282729211607,21156363473349372679658373567293813447137163897888643307620694170417563880134560624946895728396214917295454653083020223948504,314022468434755028940882598283712479022623855497897535940713747206172965952425915301899405888790772081781593079916249,2351397213544024678983487081296270601226969440231478968198016199964311596547060559846875565945795995755014687013653145373863554688730,2572472061417513197083710245140172628031888180223283658587993648641693450995422462563781841224050657981339979773582091995,21156363473349372679658373567293833817994250479159292634232960512345995234918953435106749807241172438001611783462615433455324,21156363473349372679658373567293846043194412154959964053314680651594135829010471155311595250683689992634217751487085155559133,2582563900555343344684860054601299565455313261998479155753279784410355326326381512830280851239693349785350798875759322846,5890275649405061774409083740143371053924383795577612335398453240105325629559817447935125719191274701191227138,9318686389029642881836388223280478967820598665241574385411,172635677713467540361295882816864816979586575608818427311146358291289734586099437702105134118474644163381840600034646780354340612,34401264526974473646414918148335366,334986226591489999765774822905111914247,368943188753589070371195404866725176980965400127153309874228504976950387577760287539387538425237633456224734354044348573218350856,200727545039833596032168967220389947145,6369132329543478933076940515131322925472148970397979390888741964732332365207304874021264589683672310155521744712520286594938030624451943685412726735,38332820853851932243760077327202577142003864365275773120866089247746829529109915721061171025178620423323705780221,2003742097907775023581913195842689245292543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 41408137199615423310018613041020270807438870559848457296497279266661814435970930286859897230114056103937691526695086648741992000656804049274899178033717875838414878803129985555664401234606235925466975642818392369006821747959607389753042755934107773891798849089474039302296640609511172182466269702314688996541384164600439594518968273586976781361977263738794680631460046340803640375262596160427172587659629109375916710762058086650035567880155374326806033791647505592838747293134854861138967519745472915222268314523316514610842765772069824819601814218721929258997821857192358551553253505865850528421145593486437138488745874473563359950203657402648294569357168744079697592741075443369527334050406244381186641246097211698808562571968176956530990118746215493552928104715298211131568051229301772126385661974650022031960025710084632716957241928959189652936268989668018651179459093029382103537626202094597227147368724102652679377112097187722066986009282998421458496168264676382997491625366399649050779212026453047939187759393076025943297280569271516395893316664480058914907011944348832342817240244742966384523641181250951261127428730422391959332806896574936700850150904704654054547427367296656570331580234011069419580768501124522030386685755257050264819485737734811286665784005798355760636664255587207992399512261660701070180176669504625961578934542773144498199101103185831719452807631344819078879822289376064729488681504206912348738206204449153618254151182461515924696389624533915120518102926146231507126492726593648513215488662774499275725041763157116576412123504891603353576818030815251722099539414597357336758616892896417643346708991711496130956558172362368602181844643723784824582411476138023929890372166272479204731851489347471425748159140775507760940412629964480961904750201096552535442953009731689899475020227356916868028837286995406555382410429767891058019376093416938246406497507065617316192990462094676924191494807384504104395811758917860029632203809206106638299355531169398261921898596002334141761257997555818988217685814859269871384069446285701856852601791420466275791657204396162060151329393109169525024596140875169540954506491626539287295067935178682981520876596467365314869666563034154348906151362615834151490851171859208895176664172826405192307526154485473963970687042537757297523002047751675357212435323881998094105018202317872731039655104303067435943156413454998047517760637273019952772908964654475534473463985774990008391676768764367484929015086562219579587340531606349389062109211346300808699758119639586063412188868535308154571022685149167973265022991813874890394025711248528033777912228514656247327814561782782052018629730393423124019506570623236199716599528236172247010730807561380570106523263623963154670611800953484754144565244833492040963465276614549396891068191938406671548596647554382946485827801304833297779882575851450035482161677599485)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2572472061417513197083711113011215133538425576478083909882421146553973747249124578275125890572921591587659337335159498796,1604378042972228042581206238733214829042679740347590797,4287252296636154093324900445550945901323352163395361649931828673900577158899584046988077353098596492989620450406818752655,21073691127132268110509751320418068478953439405376057275618004826827802954156064171263929925698257732978064475092552912054416,4952056379684330959547406395537,4714346501600092891179363772562,172635677713467540361295882816864816979586575608840661201862695541373361800446477690994113949990818252859251416908704319533066387,352697077264599920803353134248035898901092165419581260956414901046414758871315877118155654008775364891069393619917158687860435092,362850896945218139283254553379419262072856461349912620484627106541829631824705619390030560281129391666328394636621517471413807253,360143211697053281021947508277717031893719315768490924610437185076385665703801688117530585275168317859592661032167021795799574678,44375954377106854717844398761577736769731536589998540582662913440740027641025603094438226916778413118286600857811794392098967,43714898408316606118892483453544965729903131907034259363378264645465621849789291748613037706338697833439009645786771033794712,44045426392711730418368441107561351249817334248516399973020589043102824745407447421525632311558555475862805251799282712946841,42723314455131233220464610491495809170160524882587837534451291452554013162934824729875253890679124906167622827749235996338330,43053842439526357519940568145512194690074727224069978144093615850191216058552980402787848495898982548591418433761747675490459,172635677713467540361295882816864816979586575608818427311146358296226851374811013136424932142811313009801091712792757099653343388,1414231471828726090639735872035756580696773227387440556532911077738921495410795728001720056303454766937081647471342052137649955776669,94907467507473810509993707632368991511084779755584823616451433616715245180378380943948315187691146470668351281189206222120498892876896381086,360143211697053281021947508277717031893719315768490924610437185076385665826395344710630470804794168967835763751668988057122613407,94907467507473810509993707632368991511084779755584823616451433616715245180363571001099791648677694195953229906911803915223497084948977920160,172635677713467540361295882816864816979586575608840661201862695541373361800446477690994113945337952330416865898563600563264661665,314022468434755028940882553464443511947295656880339133406135003117542027368653066700983787237201510925773460610328738,199851531596948561839327805752223235611236638239092734679073158930164353866249470127977190586431851751557506537599142020143939442982130919587,11585384217220924134520716263716917909067966278758410483793060608585737230010671967295032699120014969627318255580403726308034717188991140,11585384217220924134520716263716917909067966278757913039117606642665435202681099975720189409792901545953800470542490634779458742740166821,1414231471828726090639735872035756580696773227387440556532911077738921494808144864676608353394473318555930233342708016893374140360870,6993494234681643823750475663189616891655318646085293128799577559705020826244571752443161196693075993329196590630201895090281418601390462658534287527,172635677713467540361295882816864816979586575608818427311146358291289734586099437701614436047697466895149140900741871701283940520,11585384217220924134520716263716917909067966278757913039117606642996759482060405306274554217381152982436172130805336196385676569050458281,360820133009094495587274269553142589438503602163846348578984665441098340314377809277137979900940552440126772766370608571958274218,2572472061417219615820755259013721994823390175153775653265678427344238040110688385292498043791780938903653941720530397355,5366552050367791667907647911872223494853367146380110451734620110314159862094239495359341513952944883219250781444901021868,2572472061417513197083709877980721249872246021163738180863057945538904288204005922414460402031362003118042410130478311597,21073691127132268110509751320418068478953439405373343177630170689854703928967216516310351974845188780943215015727746909317294,314022468434755028940882553464443511947295656880339133406135003117542027368653066700983886277241094940445714640119983,24214229234569233267514989086141186807236374601123670323683675171172235933944791165546244651041028388491156363104231657171932079666079920,314022468434755028940882553464443511947295656880339133406135003117542027368653066700983866470199728468569570853103793,11585384217220924134520716263716917909067966278757913039117607548837244890405439520142351065371979389510788689476605455061988841424529586,94907467507473810509993707632519628506904156190656629634204771740828664068503565745786842274829140661253144912901632071358347351587410782437,173312929573678060991761396263271120019957464216470913411184833936808542025192830511722115720673904482231308652832966153844402448,2950293190222260478131793987811057925273348634775477654408701420145751374449806137947578034101664475690636767409836637512223955200304,368943188753589070371195404866725177013562452204030636972425689003484853451974328036381566300029908963322315913976698454673566102,22393018244029501197743602727528929,89206887559404547601705359871993609226602144342850635171105888192729503290068699804238949036286931363168996485120106302080691602199846769727041240672739,1698261839976292330686887276256536650183376626709117130098207435271989134614788154701683009296153026405912327836014876480575406371666572253178340,94907467507473810509993707632368991511084779755584823616451441040074710142201360549006139927527255158877033810174210560011443473537243916773,38332820853851932243760077327202577142003864365275773120866089247746829512775032556272447055327192005438083279335,21073691127132268110509758429283382766624276413287831199839159202066594294094579028729307881936310295690818086266001376258536,2572472061417513197083710745762130192619984468846589737084362833885956782802366009205791314622406347282802206450976401897,21073691127132268110509758429283382766623972849035007084943128139433735662486393835574921509393493521901477768525521679919594,21073691127132268110509758429283382766624276413287831199866125730751974218713414663693057742011967371056821193066558380943851,21073691127132268110509758429283382766623972849035006863965907179976325378390254293635805611189298624543533830909202631076332,173312929573678060991761396267372382027357224429561827568914969288953989191981971615951764955227060530849002083323993734466611693,21073691127132268110509758430117777147958033610113461761905726937064497100517606287597939010238693631227253385050126509255150,314022468434755028940882655320719452122979307673872335902445057371546313366269737612619911070775559279903882644400623,314022468434755028940882655320719452122983831133736376063879934728215996076498705067652156779804511246767205967309296,2572472061417513197083709877992952417730685410009022645464740385102675631321251089396529324817150074873149741565231606257,21073691127132268110509758430117777146963144303682360261461095862527945159247321530179179500567104218153851394409545758517746,2351396536292164468463608112800685105654478912239706409765412837232726678510783501891805162715616364515550966679538313471465284020723,21073691127132268110509758430117821966230775653321355657705990596405448297714198259675444097691730285771889094421268310108660,2572472061417513197083710512138549631529399729900925594710270556150024633164133010742428266209646374166869532909670345205,314022468434755028940882630876287614662702256959568236656538653478439502524399140600842701894852163899183145253186038,314022468434755028940882655320719452122979307673872335902445057371546313366269737612619911070775559279903882644400631,21073691127132268110509758156511187765463957743326150087249660757174314689895115537194078058261235632013327930546326685723128,21073691127132268110509758429283382766623972849035006864033316920073353996921086710532052114519993513388103557078320597281273,2572472061417513197083710712464744600276362029214617930560948817762603547674559995408385460914644411171585329556728424954,314022468434755028940882630876287614662697733499704196495103776121769819814170173145810456185823211932319821930277371,308697191981920974057113651351937345268804670365555894389166160763345960886381835737407224787433521242564401358492797688170523135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2645590533223382852793472961753608539443140604763769326865523354378639693590691776705197237062373588908269082393992575190658703961451630437738631937985568527072370188901695702299076394455831373830741377984154349816144614783122731666778139683530784282848868507502882204086968857471812253574750198163556124476058761221917272911293954791156983124360192417207894070835585462357774049979424471626501494485786660741005639330205401665455264154083863588991039982124526942803979841086799843855214863259347871878025835973554154581297529893146491699327148552131223875235863808484193786147690281792456019714516847413914507302195543906445570838350467205413799750690953763214633468711135299324922233634830770549881044392291893379544853464240128465396269191338835655202647011788020238280578141546279227663554387368959673277783000808729547280091147006502551709432914196329200746137109081975465180108169991683057896606595203112150476861205302972764972078968103632507080274588785781022729143120562079633059980216137539634381014570449333045803993504468865167847063174964973972579996728507068790618957530770248727873045532490408751004977626857934221185390696889327338191167297432317552993547374003421843362041001242545571334787162434779891198962179818574458628402647181655805068788094178851022371503637962772134353421206105712642812452021996224140572914280823993256440991864063339443350073962728557820603598100240033158360234972858087738739153016263056293081205367310889797498866714472480235681436508059320918594927088837310279924798940640013021464738450606539778530680103514905770604959656945186870297857257777657722342722455555208318664092831783928469910469676504016628232494270063258029311089664715788690058452387380872007815192009767293924946126416653326561051390946501189183225674772239001401132261615062649134321600205265499798968866182125536695890629994579662296302777660368404669874275022451872436212199984234035089298598291425325502173291924764577666234948209364428980467554400109049706718429457291073470471781908595267105039255286873270889094355525888473618119317406650356491387411747512681354116990074383270332342546132691277839369277379728608336656510695290709724709580267356866643086044119928753095421196332519698853456700095129545546127248190390713406281143091596687209762174166957962488113391119481864058675317924148609143973614249064716077913665060435769382624706246484774139836291405423842528527769909637701689048767990938353033497927805764232007521935590793974562159095663556587217165507141417080997947130835270359608011921556663868884992909646143019598475958731533967653115142644317963495861792747513253345240383826281585664779925941599367151415248227980885784174914501981793458077965359456421323002079065438872402736437517565732728035280008069304818971116477634458458167034707281528118456396583434740915166586700284869778766071343489946249209920483035828765287923181512294559564080835249148903609768788301284540524771992058272829634512290094920067213738271645861307439443648581397618786690861826794173879849159794112048317261096952887458782822671974818668673084700532540)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1414231471828726090639735872035756580696773227387440556532911077738921496013471063371942852317932573045944533760985088772017888537156,4679299420636222197724620271424165038821193122524767362332242629429828514968570719892518765784477590137973413,281816538684227137607647391347250866854,2572472061417513197083709877980721249872246021163738180863057945538904288204005922414460564389678871177514682217117362857,312758719854168261449276053606854058471389523454260339939503608360574462985869090779102064515992234010589350811416212620609432234,308697191981920974057113651353851423353980221396105386644878438676845182570856529249783659245326303675566638258874350381264120491,38332820853851932243760077327324127347492883960325467851285281118196219791202112278195943358685699518070039620268,2572472061417513197083710245164618552264016506808302663097616287625751620002743221246601460098991225485597050499739265711,9266305612142446974292678213409270728716274521182416552436205681869940632707306459588732100143715974211807923,127611567303932744237049807640706919092,951961242420507959821991313533668205881932444897557262220528250706871009675216760306727796600581224770230,35121170814043374185726950784925968754436216249919235406042040079928985580820619985536583380387606135800602080937584210586300,172635677713467540361295882816864816979586575608818427311146358291289734586099437701614441492215581108222364476422330731429210813,38332820853851932243760086279567341539303361127429405351300691017552250410536226694575676551522343916395726744257,2572472061417513197083710712432152024533497107051969285544276500621746511497885574877878732212403413653696580298653936324,314022468434755028940882655320719452122979307673872344131173096559610098868273753267710649680991482581188101344963508,38332820853851932243760086279567400841136644560526549752228800300388647155083563352394269387727453983385491450807,38332820853851932243760095729983776498299691403816668526720737047565694402097179883027430776934429665125841611704,94907467507473810509993707632368991511084779755584823616451433619429453677038840269001148152440649963616818547785034755901633518082885528506,114575040408694509020321653049675624505070582982488899258440076436200441190469187350981442524323304751821279440258860416553104189185865150924223747828670,710689114640071587083912561344876733471021319228507992715976813453730034513197906321183821365412416562779891881825837616209124687685788459312626233684110335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 77092266953058943065527768205366442775295461633044846125810337640073761743279007385527870852876970432557509551439832877733820424968722021116554480580002405014133237803090118829023987239821742473922129453264203013396987526554608384518648075199136873302700376416984511644788832728248333272538250947092892301554628020720608230124321890014005888993950338449720576498347913724589562264805653980964983503820981680077624247290045090749072341046889797642208991143963762515657297498005722586638353993259122187958395410285709735751776828282787759062019359950524227983206448034787120132882718437430245625929786706256852035443252074010276622995832863233079976631438748828022806104644921845435872333642735206377718361704039551306457084184988814678629254567793614223511625778069255026105942355530086393156423070744750361792350743701937668603426795810039830643737772837065983757643271844354570523137592477047328243652262231197739601067814206291257865491690120695230358923891757724487776338146295895936437122793368655552518502698255549699747978826704878202325043122864071606338284798666862145384440321176212059167076253546341690872448275302711517610347116135525236970425014650162012224818015100910466574262897555003884551081931360338425490427180525826579354428405307021995472141911785646498764944984036709209444483274735663451188147299484327732288063698677313523398864917721192665517688153190930555154283967838420335146693032047845241743104299988680647261162169390592414532093554055222457350391848605568121605239670838325878493368945468600486464053459909621145604119323781923713064408645284343117994465205286549819914806985716848473553822128941422840834739568397976441466257681430917916734650409564548017440369330028252102940954349158332683083019023372309464546432469727106420242895540402781948571227014168777703785390588706345469544206537538802565290001797153032286357429016377044758054487496311733706286273557408315897896196117956161427871555435834650172310397196780901726920739691076781865037159338558019147587250172973717398077018275860069661017477694692632183972883844594886261598601114360967787316929176898036837267426215081080561104040204575578633164673855145919396275430920591650246334718195059684876022906364020091581000493307974436230711536871274439456801113123722744883982203302116391690669438537747263414957162701511638676549840449286577639289909900430549442596863502381218197272094789349762460596338486021697063617151858867897350524403229121043913147107102517908070531545826739327482697025326797256849628940413525566482943579476100904852489683318293811820061243532751356849659897761874495377102675423074368273938249630359153844581251697147752739004283500176263280436621878236188006760450337728013577999358631341680200213737095956641483326980878359045520573847330704344126194607856343761239109259780678958608738288853516249234210357513196749119965604478074271199472806593721032276)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [35534330794537279706862531517006583560420844156815014373847417568006521453462232337725593027497902746462940614912639915633747,4679299420636222197724619907173747746496992325125659832922447633978546192692410485177691939739924114161380462,379097008434207289151948820852139211423467596017379360648149138274083178059585065490435300236522064837400675670802912820582263919,38332820853851932243760077327202680894430471276416685845655801562571605670876036563131194904772479975242252528764,314022468434755028940882598283711993244224109803879061609804351121335071737710667455245040239210770631658779023879347,4679299420636222197724620453549373684983293521224321127037140127155469676106650837249932178806754328126270696,1023772406735364766994935842199919654836276911556734199,38332820853851932243760077327627669357379694263616472339349099277676385630836554046145838483007061182790370438562,94907467507475164931102340882986567667637589941887498063372045555374811291413982490846686169978071773163816416507587495860035396756370992557,1414231471828726096796751031103425514711495018972099640208689382004692478884762401988815197983208757132799795641338563814674158169519,17263833933492492376637080173212143447479679089551191554381957889742098486231541050768950586861738343303064535318642104772868163038719412,127611567303932744237103850836235365813,169496529493037432234553472461215641014,21073691127130765043256779348328752904069414355566136863926727207116633799084172676516270374612026348277335492859504418205111,38332820853851932243760077327324127342969424096293535144447112512299011566250312336688844545657033938965417274808,57290704770512026204163896632849341576440370348730721311126139369103530608597341489241810354208141991383472772915188418068112804916731431360680125640126,37484418605178031765825618570587583,522114914923080701494941041404230571295079472173102790012264422132052428511932498035474261387569668346134923279707584,35038538817944593257648595035614878435176004813849854342464762381297544317150481762278752499376964440170342305455631096720833,41649098505847079247178947661274371514747025499113937852737986372319566117855804514377140644719611456873085873954101538172354,1131140821794732296666586695966478656993130064965320301449253569885998091217083092917036830833676560477635,18824324462786328761422470980054469,25453227270485988572845823069139694282099121655423525560449359758616571045397298491002820527976738921193270269458356499492294,4199373111202884625542819261895,14767317536989552161659943726984648,4610033531397017649113932404604449740541078388115917212243938979272068276562545902285105663666299941236096261671826337225,208512837799821218388752982582392375558956004601229521391201155142587352081690725835034514899040874083558069134536355446039621066,1708137167256135421040664433314958340578967589693272239236719862928077233757767747246644901022128056380133882451712422266888005987787,24502874150370311997626827445579212,34401432907374064148775029998923213,11585384217220924225306638791888862779340227692470763369065103983627775316680273881942217605369145126646614726971065636408350864025169360,1023633074170197694559829466499193331643291081098057123774054093039736081400435367538754711156639418920403,23139531379720118476514119491024967115244036149771006413143570892549741597561658826894129423477822086970611499100240194153940,4287252296636154075406122022132795963775269644837098621535443974110635161416320167826983389132881161581289101383279160789,777481973821236551115755660680682460852673171943029840615857658923214777032489520906818934252418391734309235026786133342935364650784821075881430,427425235301336513156134715113876712510497411569681219710939631138669814693966405960179641622383581666991789059152685130058257377533060812725765952088681943,21073691127132268110509754054781925052456218766086206561008065766670293985688272378568606004879247672231219903236573155667416,469168469096675620053441081269662104443872649553344500163380234433548371671401438874707181940018660735401055473479131,249805037834335306873685420383351152146845061105025260654413888311751117188963438412846177181784851158469616093697528577233366495,21073691127132268110509756515438986357283388070539892962819195977642298277213651422498646075575080274191090590653679963057637,38332820853851932444021105048768342527898759622668284313567902762904141096820913670788884574772952317306639330790,38332820853851932243760077327202577142003864446172069774951894533656100987364448963821438585914686473038427434471,38332820853851932243760077327202577142003864446168778765837252121571791048999334262811473114183419313311730216424,308697191981920974057205398020732722482218674513964591598840420381853895478962317225114779599275110118287974853014577047264144873,38332820853851932243760093740447997247624906648422743201084436782410790357824792681015046653079078579341688417771,38332820853851932243760077327202577142003864527051909776403813917657146248423340984732871853536403916349258182124,312758719854168261449276053606854058471389524425661498579362765135855170485663082924373018757418059682704466341531888914094206445,308697191981920974057113651354671642363558598081453164188758102051997503099170996535146229186446004186282962045034179027957558766,314022468434755028940882639032886561424877164821182610225467781322773827215618979932048751166240485744078951341469167,38332820853851932510770699922571725763128226126052379855129311654790040249719784905820907253110563500900080528880,38332820853851932243760094735944387707546947427714504078961406504979144944605538602490668368658843229185718201841,38332820853851932243760094736065804513311055494646970448137876436644295372046297322568906644267524747011043732978,38332820853851932444021105050893203328632554276781140858030084852800694180960045701924208751726316937459794030067,314022468434755030581420892567966214105537482881717552591617974666661427143632067521894168012674845888975337632673268,38332820853851932444037402831098547266857006542698792615898661662146500559050942667184808446233299981098027167221,38332820853851932444029254687193209322511932759945155103254455788571836814048398105387390921034246634273293577718,38332820853851932377271510177272012001911153356590439954107339144168941273148166976775697840603166088814299033080,308697191981920974057205398020732956166917776382360706457849857768562902498646004000849490144655673345697894132674625043001617914,46359122283477600514700144686076584134051920713620920201861505824921682964511990973797267876411855123436494595279172474613243,376389323186042430890641786947793660430362120770436253724232094063520967217620550945114723420514126306970059018721187767364201980,2572472061417513197083710745762130193166360094785076011318869323472110474586372876487017530832351429115662975697982434813,2572472061417513197083710745806949460797709733780472256213603200975248941463102372751614655458419047153362987420534025726,37682762693105587653460736578851211875080682689019591332491813704032238663025133196518927543471834703586654809118516904570367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 127211605317381470831556033857941051796925692751415817624447411385553701608382599140724139426182326719895631023312396970617779458897748156009558453692642121698386732693798630902638870472554673239705096365418068696590446885772080079011962065055030996467712375061614285408944815475452253048855999947380761319821628182230602991890209911337653692579227319376524051707780551771301490973390181708204225367131672256529634627295084310109833571100958656601484438611864078941792504931730739149381857645859654326130298760029020045947146203014676146518065458467175269211924672117604999142466910753293001744186619205323001508556273073252069301833494576087362983482838131189973465735147626399005809985665699617924335428031050112281461172173432813496679668431149627299238222285663447429147176069336579776056082733393459714278876064935690775180328059160237662057801506294813922543286911584152794516586501590369142671505196210260541942293558332715115953903570761890112940727073964629749251892910843234848231573073207845826132025166022013584727961574273534142832675003520572145651284012229312895142967716627592136771302301071060721687174176953548077309940249998790147031174037604682631153402312256884556498319435501195302306605577886376498562097305347698489958532808900366333277244447260857650983973378815259818917160707617432011256709385862414146440732063045556395078415609026384810488438815118618231410776808371886773887147980396146053983950335824946353576277912091983785660047736213953517601295717815433255395260999555473586388749492611301308168860248177072899842019133285799729668023978323489760626242704037512773589055753699682363801827737497013543378075906448444084913754539082074207248477077460572770891794832859719964213162400904314152237440021089284975756940642872467534635479689238409681189108763263640622169277850827934325303833869634361640756025366169023750805376057043920960067802361274858333469954963495386270434075198628094710499951985929663007517629976693639197366870675064992572004007126984770174891168350471515777850067569416814339941760572213927279440907979302154669164113760858132287205013087817304184512618301029597644940100713923811948599666226652034999669733956245733443792929132619844008202867437123590029631162842599193551742661821042319182790779495640536331993236841780307599944289409084086289163968645614690013766155410419602782180290557027967706865170763340339024142471709415165112346390260088160870778010781419113277364341558535314540158377520076530750217194973537774598079511719044594287753217030008455636964512197365477844765846964281678439655330214419757749308039531142273947301925723859539809091210117658049991984836660866308421602020302843836957398315077533453335901671891178114907814779507478917565505212083561125425977625455232739516529347702903267995980821961055504106032638045478657717755696674706353157668786386377419537581021941236004252162132785514134001243655499720938517698651000988692150110217136752233207455249446606032044723642536708117363892040734979566044236868077085798558861898671183871114267882623647166801860218036795399426841714983166798660636476)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38332820853851932243760092745680107622287514270725780538266286649833338335688599080008854591151403036449611820544,38332820853851932243760084787597632309943434661285953125205395161842835114961057412407383700082973699764643802625,38332820853851932310521915304622155121302616971859470003596352888858391784862358012253093134349467382771408285186,37682762693105587653467455813077745287712355015861296665326178640523942611629833163821818919085375186422797441598331725917699,314022468434755028940882553465936574467071492045141623114603882948427674182329067155512370581463218856176042735939076,4679299420636222197724620453549373684983293521224321127037140127155469676106650837249932178806754328126270982,41649108597686217077322072054728388679336385811260458826895353246697356975786283618890488938663383339204860659699495798418951,2572472061417513208283255209808239709935369763778473831714220332857836301348922531713372712884730515207831070972991090184,1414231471828726091871500256522752350693034982981424692679450083498655853497199529952518196973747323372476641456166925987370131107337,38332820853851932243760077327324127342969424096285306416407924448513509562234657245950234329733732654746716712462,314022468434755028940882553465439251193605522196890568025373086168406622282900613578593027417084312080100650320506384,4599946617810740680354914039682342947134437219010015759908584249511788931322875990622864914334096162733064365240056131090,4599946617810740680354914039682341952487964399436731449144087955870108730410574395927430033406142376414070340173305064979,41649098505847079247178947661274379667366961388962820525174349216631317395121175788334992423566659003237614458437992274046484,172635677713467541112884647352312791700402295458719170112002813388918670643586287497268839249341579950130627235581243166768082453,37682762693105587653456256268847461290135839347515879641532878161721377374338791453311047220611532310274105303817152756821528,37682762693105587653467455813077745287713326417019936524482963794258786332858231364591155689014077197953521358753805302345241,38332820853851932243760095730590860527120231738479000372603086705891446539300973483418622154977837254252469267997,341189497632245490297367352387593261040564885648588589447764416959891865608045774593147823155673352262121070355040746305203842592,2572472061417513215002489436329430124960413738972498935568828392745744588955038965655529037164363889703522971268518358564,37682762693105587653456256268780691317940475847574446207528701963207474305008225696364228276151762257184849122230430947454501,21073691127132268202256426678648869375166652577857845604522097547064121407737260779273401735340448042773975341849537461464615,6369132329543569860013660709654178719875186672012746107287463471152240140124761904840984046769144475958587519874398135556466855771409548335829331496,52175932043620179828629725966049363016504742361400684636826605154658230913939313000343637822134289268978716600660006454926942444298747109999274950241834,568904797281299145559522401539562840213362509727106727497806769182268682369450603415646846386534377214278435952766512,314022468434755028940882553464444301178771538642291134500997134227192595156163014827143394164616792832190198206017079,6993494234681643823750475663189616891655318646085293128799577559705020826244792621806231828309599790622951180345793643285709158118147153396471279169,172635677713467540812271196751246164276075490368063690792713650728933745615617857405032317248377937607466278643325592659116011079,24214229234569233267514989086141186807236374601123670323683675171172168530785105673394510511294905315450228676544985241033708117560503881,57290704770512026204163896632849341576440370348730721311126139369103894873842353836568612860016835021316449417214563800759903287205000655800805963705931,13387002939258729263598771594570667916999822207598021891344637036920226726254495254845547192472463807306151869353919990645522512263021776216319438417,5366552050367791667907647911872223494853367146380110451734620110314168841194834540666182008602038389655530351765691149907,636946171025387303036255423854743092192183508379740653020342738602291623665708201911465081731070078590030524016509299839082877334633031952844346078387088984,41649098505847079302240832402973428745652133145165121248252982901209748225101389935020974560194713962864587635075043536514695,11539055837939545916989731295357006478092364941527573140212475984054363812781456362741710691398161940665844125839309310488059143235325620390591573681,12359444929237211491013944660479182323882081259842114825938,94907467507475165426894317475673016881572156721579945512864686830331530927739119884841653921927236131411796067222902600568563145626177613605,6343837335188622148298131977260671568821305951747335886149551550616469339290853264542677235148829104069737443885374345464377788492296288831487092369574689091369,11538760123941728523741561140670710431970299438177792897663614362795923974963665639945739860950226584038105620228156636567944015747479118483860598572,38332820853851932243760077327202577142003864365275773120866089247746829512775032556173399762188295674206024216418,314022468434755028940882594209640040538195754060851563801235287930721902632572515222384068028203718749494001365266427,493896834155176706736337071399337685508509767320289372504674393381636357037283436674615021171708684693551641754015581733470278547767353656841206328283100039159966969855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3950057492204102573631243918988910428052187789657973367441675311746316113220363059125177441285246114597848232665256207982239987287009253768402749616638349685730975690859121858434626280591324012082778485603780154409820352169412198497121497824045836685158759305527336508817316454555752875722343973752964984537343725979789048291448799922482079108508211329845602478596332657611728755896902956483457658605964174007340169918663336026830910027103379140033712425653509145326033503431969438324913619876623369682980640476448211474662568185982133473136991445838688761626901138598606225209097150748964611711802183541157442654126060870361132553142988768369431339747691505449784495033893288878793989535061074727829174490579973001045081815998480948666145825503615743417923954646330169682668842126892895294474279302231810441793191012321900367143951730189478415041779363925513858896722654730323446531449822216581069144933146365667447567810521495296065923237716728276059073258789223826159971858505057792477918197666867433319241111850625400775579700385319730534805239080907906035893505120923268573284433326348990446425822263799396231674577674276251960447732181964913840400446765998348510646914545777302189668839274645593414713433767160734627838306079935680311233810048447469104765735933773869584159434076788360930352407510612958018208969960079712258867143133797362073593941784540395745114700335985859689093740924949775281025015542339998011914447017835515164972519257476984083956903343714912043627094200826098906897645136482733059625685433987629549840977788658297997059434046577258881765116457410281760149258985581168730714735489130871775002802821999778777275141723441101736925503711106134806306513700458855207937406849049956031262711917587225018326049800768067910454762393904137081920884730330693399952943770382321908450967278491806732710036861183983382678235389533703454507089774289056170452195473835245584613349876547050697427772420921294099550924998645011491776573360912669403289040916672374461787135564578531007309541310945078563896523466420696901131613877539703258918930502892696535649714762377001549533959797724327947550801250388541936895416646905890697115853652784941918186464652890534948258491306791457366715107388933088438025414015918966538287318185924350426455822868161856623547525796302451521029668045518731470048424440517769355270191281808482955957755647620655884481281599975412668861383989549482392015865519879073703596799788141769701396184577225309421657686739266690529131543734408927746452345285910080982722929013124854649276514135524566076737992446528215770343001096989008656433037934418785387890558341459503318961780541737766629707108599779665310243919836196647561422516055278396542705361635404395560013279343375416787093649825032960987216219287201192199795963593738309843306640662776959354717459170395127048850992468334951392574840194150859577751660678160338230410002463957874578564493252337153128661986162532628563354251748712155541981703744266367888667937480173427991884325368250)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820853851932243760082300981450261010223884371420176733970213903044031754487170863849316988171669836975419528,314022468434755028940882598283711993207167926597729460646658034713761356456901506679328148153874715613395199354581230,21073691127132268110509758429650529982854595283279686441062059862211597835791027979705461021219233942199997448752655837016575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 22368951053875849900172929343813101831663329623960782393569104281319935884378090699828900809646646609745364231288312991674942220216892468028139886027639687378259085830193949876916104401339859243545554772711769191175162371868380236714430878197021686541313805387485918423708443426342811277430614663571541490811989363353166546638055152336135444741279211724191550273191998442962321343259386282529271918840451209187356096911160784167283230557091564995462193371131778269919210744851933011815011279169319757831916868670170823845232697013162922158884142032591505529987756667536070230245303841078483302488834540846752937684827178753267172858490773497387362110651315649624472180733270326891223992711748994089476981955553141072018217941722719775163037361266976390073797447962357044535803586193148334533042528218237897063419709297046276422973510295488540209049846073845074083102178733847333991062834296520057376654688764006050063420399073736834359102959299863517556162037065986863805285767598196789159635294017513085202202724911029400520709095907509943736506750001415215421912269769530479085464778508068462183637694469535854058487153641378957564906136346116836007088553278732119976504998113797904349249666711150364037655650722977449844018688338902667870580807308954883484622266543920632894547376264875616013345012393405515006096294467467824989137018714686383869648339365214897931971778589860274306063610865918315903990900441330976861783270443565063309799964752747981350403692575818089584777480633385195591522690629997807470090533157689979430074217702933142292317306245483523939685962100963976874963645836174267606214840544158128760371843959823735082431107903329023877761067131738784578859629425133503567692660180793244978075414404661316896947778601979126346998051280586923117838212675854729215181916396423904680892598352534903943632475384819698926857658461841747213461572863724644682935030257900557725682209903287894166798601721649484679727141646579604445132948326255372097228627306635391580078806456391528675283691500895340839515283316096735906212865366503124959934200028108711751604340289210095090119297230631715790439201856905569042510722054938175540587723955785561179544813765214598827910207453851511002650602315393991905188238413764378431400012329152152747099155339400713637252938696041935397771259198107819750163866428924370616650561634304439371285601683353472769600726618447059408031023589011654328895990152509375625657803801384086170847092303190446271675194940854397340898307370046536443918661582860153023712895899704818808541978686018565209691166697408506863130142882893927671394947359322279151828151863668857394443831236035175452632444589476992123474472546957753780416294111530616771813863008052417329364628721519976223860957584147132062800635029566627715778841)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542558132592495681007611789958804903393466409640325100559707683764588460811318074804471938118955768]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 249 s17 12800 (Replay.Compact.unpack 249 12800 3324957180209444673196261530620119117065663201752569442287941912854977304082075068565293003121515377056132157269391425886059397455999090156548257626575104510936721746213175976164968743391745445611255004922148818061394902158780739533590759450693274568771100837161009447498665698363651298858810257704939661419585011194310282954313697459732903642787288557800219233487617345024445949017443719439202890315894648151273475659149017195165679872174901688290782056492014850398898438698431655334613554534653374733486252973242967470362051244623256411064839329280793520466398936571781153465503965972177286593174615428621982112421185232424632055843564936741757847863950256792294689042078142071564859415878351054360785639100137866055311941218483940333469643493670432523946918710421973303116489745281399198664051837477502012955858740221486945413241951100925453282092856115428617860200656374580017870838042302333613227031588736185164326819965612909172392037203887341320689916819860487962849784204376333761370292005557642034791600249305805085318540900156561816497322947198673421873757675459318736841409061031877025753102339828921406863411820359863469973817818094296906099535858721418252323094359992730395642721469447161827992554297147264543013820030482760597225447585479155598386014499867172273697785974092789202673772453554831555723657396769)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984210217510586006120240573253692862525010715448399880323080 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13048
  rw [show get s18 13048 = 62420940194195059984210217510586006120240573253692862525010715448399880323080 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984210217510586006120240573253692862525010715448399880323080)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984210217510586006120240573253692862525010715448399880323080 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984210217510586006120240573253692862525010715448399880323080 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b65,b72,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j14.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b36 b38 b39 b48 b49 b56 b60 b61 b62 b65 b72 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
