import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 20341569134595) (leaf 37933755179011))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4276485) (leaf 8246941245443))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 40133315338247))) (.fork (.fork (leaf 40133315338245) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342037) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 35736342749201))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284660587363893002246)) (.fork (leaf 4358439) (leaf 4374823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 98410250559539) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 66524279136309)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 34638576148527)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4374849))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4276551) (.fork (leaf 4342087) (leaf 48933166964805)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 53332690018391) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 52233044189211))) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 51133398294605) (leaf 53332555767885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725718556749) (leaf 70926889394269)))) (.fork (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332689936415))) (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4334095))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4325749) (leaf 66528440377399))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 137996964618299) (leaf 137996964552763))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261243017))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 134704470073493))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4456855)) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4538777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 87421577519247) (leaf 105014032031887))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4571559))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (leaf 105015105904807))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (leaf 106115557187757))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747289221))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4587973) (leaf 1124119076506712518494186946630))) (.fork (leaf 4587975) (.fork (leaf 1134023806189564056888371396682) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1148876064014398190837610709072) (leaf 1148880900271092483464258715728)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 120410953392339))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930329))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 121510733455565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4587997)) (.fork (leaf 4563499) (leaf 129208120270947)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4555241))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507192058063))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 141303419347153) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4530727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135806129692899) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 139104664330421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 1242968575345848894931856703606) (leaf 4555255))) (.fork (leaf 141303956300009) (.fork (leaf 141303956185305) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138004481663099) (leaf 141304224768221))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4432411) (leaf 141304224751857))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856)))) (.fork (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4489729) (leaf 4555265))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 12080930868) (leaf 12886237248))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 116559910174766) (.fork (leaf 139649654702126) (leaf 105565196386356)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 139650057355316) (leaf 13087801408))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (.fork (leaf 139651667968076) (leaf 139651802185806)) (.fork (leaf 139652204838996) (leaf 139652339056726)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136))) (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2482187) (leaf 2727947))))) :=
  ⟨⟨⟨(jointC h 31 0 62 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 62 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678347) (leaf 4137099)) (.fork (leaf 2482211) (leaf 2727971))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678371))) (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 33891401774) (leaf 22348726324))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764645428) (.fork (leaf 27448999988) (leaf 33891450932))) (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 29328146496))) (.fork (.fork (leaf 33891549248) (leaf 2482243)) (.fork (leaf 2728003) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285187))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3776707) (leaf 4137155))) (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 24764923990) (leaf 28523020374))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449589884) (.fork (leaf 17651712126) (leaf 18322800766))) (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 20872937598)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606))) (.fork (.fork (leaf 22483550334) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25302122622))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 62 0 2 0 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩⟩,⟨(endpointC h 62 0 22 0 (by decide)),⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 28926001278) (leaf 29328654462)))) (.fork (.fork (leaf 30133960830) (.fork (leaf 30939267198) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 61 0 (by decide)),⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 19 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩,⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩,⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4276485) (leaf 8246941245443))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 40133315338247))) (.fork (.fork (leaf 40133315338245) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284660587363893002246)) (.fork (leaf 4358439) (leaf 4374823)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 98410250559539) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 66524279136309)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925)))))) (.fork (.fork (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 34638576148527)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4276551) (.fork (leaf 4342087) (leaf 48933166964805)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))))) (.fork (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 53332690018391) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 52233044189211))) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 51133398294605) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725718556749) (leaf 70926889394269)))) (.fork (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332689936415))) (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))))) (.fork (.fork (.fork (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4325749) (leaf 66528440377399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 137996964618299) (leaf 137996964552763))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261243017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))))) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 101716973527189)) (.fork (leaf 119311307055253) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4456855)) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 87421577519247) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4571559))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (leaf 106115557187757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4587973) (leaf 1124119076506712518494186946630))) (.fork (leaf 4587975) (.fork (leaf 1134023806189564056888371396682) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1148876064014398190837610709072) (leaf 1148880900271092483464258715728)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 120410953392339))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930329))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4587997)) (.fork (leaf 4563499) (leaf 129208120270947)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4555241))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507192058063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 141303419347153) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4530727))))) (.fork (.fork (.fork (leaf 135806129692899) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 1242968575345848894931856703606) (leaf 4555255))) (.fork (leaf 141303956300009) (.fork (leaf 141303956185305) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138004481663099) (leaf 141304224768221))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4432411) (leaf 141304224751857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856)))) (.fork (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4489729) (leaf 4555265))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 12080930868) (leaf 12886237248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 116559910174766) (.fork (leaf 139649654702126) (leaf 105565196386356)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 139650057355316) (leaf 13087801408))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (.fork (leaf 139651667968076) (leaf 139651802185806)) (.fork (leaf 139652204838996) (leaf 139652339056726)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136))) (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2482187) (leaf 2727947)))))) (.fork (.fork (.fork (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3678347) (leaf 4137099)) (.fork (leaf 2482211) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678371))) (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 33891401774) (leaf 22348726324))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764645428) (.fork (leaf 27448999988) (leaf 33891450932))) (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 29328146496))) (.fork (.fork (leaf 33891549248) (leaf 2482243)) (.fork (leaf 2728003) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285187))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3776707) (leaf 4137155))) (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 24764923990) (leaf 28523020374)))))) (.fork (.fork (.fork (.fork (leaf 27449589884) (.fork (leaf 17651712126) (leaf 18322800766))) (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 20872937598)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606))) (.fork (.fork (leaf 22483550334) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25302122622))))) (.fork (.fork (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 28926001278) (leaf 29328654462)))) (.fork (.fork (leaf 30133960830) (.fork (leaf 30939267198) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,43893531317140859200334999466348546,513829190448619188720340997,29856974738307892275596510602104839,29856945013238511299420266272559112,26611551472501694385986224773140494,200727545010089187232405967261389066257,4714380351965818014967838674962,2795589178279578608743152335584827031729545696354209435674,43567507215594198805125342282715164,42512821916204311943080085215842333,180786690887057399296261342489443831839,3763488851832612090560235606056,180786690887057399296261375476134842411,32886730854116157514563312765433374896712696565808,4496476306026850073976747790388,29856974738307891843248747082846264,25151990491887668129870123727786042,24502874215652748996693369538678845,22068687851214777970012097658523713,40891873363221060489675871935041603,43567269502090665129625028923592774,36348583872420101366445856051204167,3169205089899514502266808701000,281811994949073091083036218040371122249,34400878286054996355003299541553228,140940972110,36602664120129122504790,281815159004971260743622292214492958808,3644650234838908665822849798236,24989711405599679413259709092335712,147387617377,146311647339,142013272172,3644632100508856551023087980655,1287211731688800043706501192404475069912759643485245553,3288099320137791868688260272243,3288099321908733349556975439988,3723878398533872701730916634745,3268289863133344097525284802682,26854801702185222375792807223038076,28337441763843861024894,3169281252668872079474821173382,3169205088866370713557492830350,43162096766047774152942870219264144,43242750948432238402841872903016599,180786690857339584946068513693184037016,271180037251692689122488069898568994972,265862395022569459364472591800288678055,265862475835286759219624245176182509737,32454242362093741088905258800255148,289791500535351403257753963260164870320,760349891013496714025773096096321950924712764856275122,4912455596463784758257670164660,2911758289621937579575088451765,25962682735907564155164629111148727,29856945013238511299404873109770424,4437082994599965164110731022521,760341120219373510069379499691123885335545539798700219,289791500822561956476607493682885169340,311059148824479106845913790120268009662,904032306555553959086944797447808493758212629883982017,41657524977320113908159717963498964063937754140869,122047429718497046194311240301905140033911867412682,42594189297145527381072347183255756,35374632025900666463176820036079822,4912455596463820795857493037263,370210605675735188022168430346980233426,44542568424457712653901311507501268,3424329589804749168920475707445030308054542324329608958339328795054301,30830976061325863755319076650914017,2693952182760441666778899550436,40242687689799242288995239051301095,364893693692595524530553202105858855145,2373977959347879584934389398718513078210796,29856974723799453788243500499112174,24502874109260193320881697697501424,265862475864968302991017218532130722036,204715715824799277322554708348766392565,3486193907448872446047302979834,22392612138036380899976930207600892,3723869935167475475813290905856,1101580559825538042718301262144090851154053824177017092,26936099741556029352577140663914760,265862475865002157194043504385235357962,25962752089563983933327306921513229,180786690887057403723516010550748516626,30506011845625926320801136804270355,362235237938739197499084771006273753367,2341300879505531343926175861288243801035032,34401264537855543892709526683783451,42837340469862738669863241236418850,43486615319706200879726026239840549,366887535923986403054248095717254959403,45434994447018386152554990564086063,138791063856,138791850289,138791981362,41944676733798531495709248820711731,41944914447302065171209562179834164,139865788725,42269195287456958222492404841287991,42269433000960491897992718200410424,359576781709455861038937973864737476921,359576781947169365753277156885713064250,140939333949,140939399486,42593713841115384949275560861864255,142013206848,42918232394773811676058716882440513,42918707850803954107855503203832130,143087669571,143085048132,143085179205,143086817606,143086948679,143087014216,43242988661935772078342186262139209,144158789962,144159510859,144160362828,147384930637,147384996174,148457951568,148458738001,367552149684165356276360816226419544402,149531955539,370210605913448692736507613367955820885,150606156118,150606614871,150606221656,372869061667305019767976044467540922713,372869061905018524482315227488516510042,42594367514562262008261894023057755,168822828084160063169373619486225305948,42269611266746657269405941041074525,43487744333112172858460556668047710,42270799756893072633023721590886751,44542112777886345611356556604084576,45191149885203199064922868645237089,44461220852975272587126889360789858,44785739406633699313910045381366115,43812342201985809133755960339599716,44461379309302662587322272380752229,19148456740462739700920832449974630,19148456740462739700920826275926375,168831103921424778598484417481879261544,25963197756440607443559670334099817,40242836246231619887554211526119786,32941148949227127364717948587413867,2363089587490082194938755411020796789330284,26936753373896771997326899487871341,37159692081219635016118158491750766,36672854840490146402280107889758575,3644646608061341711345616720240,32291636424574613711617968346075505,3169281252668872081673844429170,4437086614293784211702045217139,4437010451524426632295009489268,4437086614293820249297304686965,30830500683885788332523516058833270,3486193907448908483642562449783,3723878398533908730527935631737,3723878398533872701730916667770,3723878398533908756916214698363,5070913132336882697304813867388,5070913132336882697309109883261,3723869935610413541557664485758,3763492480381300689683561189759,3723878398533908756920510714240,3486156430305742534773857849729,3486193907448908483642564022658,3486193907448908474844321943939,3644650234838872628229737812356,3624840776211147409582806471046,4417277155518394959670354579847,2674044787859293618926168248712,216680227991626147812073671582868935049,4912455596463784758257938600330,3307908778618033211142551572875,4991683760158784831759117455756,4991683760158820860556136419725,3723878398533908756920509665678,3248480404358026903089242706319,3248480404358026903088705835408,4991675297235325671585865273745,4991683760158820886948710453650,4991683760158820886944415486355,3288099321908733349558586053012,3288099321908679299764377227669,4555904681762703998716461060502,215350837716757361802056450171237142935,3684259481425906158219733635480,4912455596463820795851050586521,4912437462133768681051288768922,280485769175771770241790212776003834267,4595504256057592763350442840477,4437086614293820240499064181150,4437086614293820249297305211295,4437086614293820249295157203360,3169281252668908119269104423329,3644650234838908665829293298082,3644650234838908665829292249507,4595523601084369933857034867108,4555904683533591429792578015653,4555904683533645479586786840998,3248480404358026903089244672423,3248480403177309174984658391464,3248480404357900795702069694889,41216362206317068411627154429088170,220665883688486002845391156710414389675,40242687689799242252902669551702444,281816538773338265745710202053815701934,29856974723799454148540266781774255,25962722379003041012127721604518320,220668399459958907385740074008964403633,41216391921713714539212265485668786,26936277996459205673996728802873779,220665883688486002845391156707193164212,40891873368057206489992163032306101,28558900523671823896985485186175414,28559851265248772581947881634042295,760336735714396183146176058533612754111600567121285560,181245115454917082018488752111769658049384592708025,26611551472501989533895802172477882,270518505991866497554382900825954390459,2308633109533045621389528261846635585475004,2896563935180329289225474785376220488995261,2341300877963929563555027906908830953804222,265862476172014914599450145013847560639,220660853759855111717377115745044271552,30506011845625926320801142173077953,7293363318422524365229312173219874303501574925255145066969690182783430,2983764622806425916698300376969265524183496,372203474579307724337596985681841820106,244591987919657472651178308204752179659,51026217449393122343439461812850052536437865484622402248708556,18912333322331181515754800965945748105815396814,30506011840787713996916018015605199,36348613544294975356125141701792209,24442999813296436505318398341138542799347356114,40242836246231324721562065900442069,25962752094399687247816819930993110,25962752094407951443202838046872023,3424329589804553009491244873540470740817804855769896495523575317336540,37240900967143111301280301044535773,25962752094399687139712835882324446,3644650234838800511252675727841,30830530399283615249887734573470178,760351718247355291523637453562597436421744269419549156,92815613369661100180999679143036698266698789097957,372204367015233805325378681560091398631,26936159168723281982628836965650922,28558900489820129916229604101591532,28558900489821163078034912025481709,10544838505996790878585371873455051089480949450164382470638,281815159004980933183323050757386932719,26936109645077081523396694264648176,26936109651121710621469840138179057,8141604095638547892120304075643675190909192072249525735927,5620408538847735341439116704470729969573630457,2068999877609126981555367684919829447741946,3486193907448872443848279724540,22068687921332918247471179847045629,28558900489820572728165963821748734,233954512812614968378001871479174435327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3476212526091996868723271068938927078588620301478534414902706634811887634642514333192918033545181806694536036844273625051822648326428413016009917352962123338770798081252043912558331397234596981106881688820341351884172821561404374302773294583594644020768329868466299745936546076657567052148243291440831366882422498827951557502073090091600752918247970640922016871746704228869236148779558276191356664755342313650766517609079329001442221973092427823176608104471191282337899867026788061564640755541824241838847269360060780916992419910808616446626868289592856911461453982096170125156679426114682996008751802523677043899244626284076070439445400739095951664329607742394979846074885999889309675844027081199455344215490047349890513764486223373166011282809200372604686733615555350112465460487553757507892551570132063262282631132190471903222713021825568648061335238920410809751205743672221492374181406247843802232115583441874806587744395859635126420219422272947105061404619328952242481207428410193035781631394240169964704887589748549691896013220942032046118413428423574220955223500999121793358291034936325078181911422206823977514481053870878116273322829881561786923892293995900019898219232112941664247347251839378472300857456246977100356761202629194766622811084481595645719424032635829858711109095566852000087023081764107338152216436259350659087798397555393149492108345867186822480484047675607179646566987113486542242806120737912954324442349115573706328349290999169541509637059524526477621640822594438161529184463188401242746582908029982284687155028853715219749876095506288996676611853909788050747032503091245670112147934866105033943538151576299259585340634855351907191377106638417899372865196780793088119992994850495691288559614114726605282000493753112060691523856945881038898639529436571569373549596039987103340559691840427502346521898213815727467429350868460286810558740092617274930267658997873109672411212385609204736398783455129096310525016057113193469023840217771548724528755806892666661048207040529778028265455480441104560989043378528052821138631756518881688419748433989016984047079618211391393002559935074291937591832992110882264117479884366771081742942473930519980393184445474880348526549183879793350342879504632898686910033903602832373075310260027562652911997939899162504958887805169241701729251817579955370664653877085379269865313482577267026629579254955779063129689616541924449503738223863596198381606333563741571950337466536680088880503010209583689261044433901427544367385937866194555275761077587743612663245326004733218821396482704595978080472308899828125245332946083804776813956637660252146065882957500481567905957312289952430245507550314022940451169703134680394440546486392906473763853503315509561188400667656239446833086520635388742844017828610581684456368602816826694791694969717424475753504381540253264880110515714717376297051701605253134213461855315466404691481712672272828948202234239306750802028491850576689243460515846142727161131928311940541447186860766268502032375971224922955623764882297927359531701824110124582263258942229738639227498498204051453314609149012448052428036776891947191997661842698194929348655031502772341151381870898711390901772937371431797819904679937405461811396536093174360477814214191396321323083006521565465034151560211602536787252294119134506835335246849916545705164881864562722110727394402370194971018616561348519274674986364767102616048359156427366157619355552343382231086692044564915789665506432495509393815548561598271438678762122987689060403492640559080277487546158058915647607941499632106323831678346608456244161680900898623584495039926599791599114582763309933989927226848195953216424805812714320347297192608455914724853349097530431967138549553369392709581791361559799606532645747281210590472415642919773601812182263581383266568007695015226359344362432268830549048997960750271911994658872193265927198968782886332039287093718857609409759860804238769593868986981636447834965628917516730156400618437025340992999489906957774486462597539309590395278005740190187398223747123631330208926443610530164578817918251092484397712679319635193367271983830113104747993015319752439722718356994027682181089982669482665158220550694093548829630143029815646091540156958530997058276766)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862475865002155865607695309296112128,174443973988401363246565036099699655027577094983116954663274222082,28558900489821163132080306577183235,28558900489821015504077924302557700,34238985495089327422093531833012742,3010987210212751952273990880151396398600714,281815159004974888111430989679873495563,40891804032533788688449568587387404,265862476172013705378482625205320028688,2308634438760962176933665933857890873119253,11329965592705742302116361449866802615818326552,29856826164950110480508988338770462,16414829489969283978913743081716961676645405216,30506011845625926320820933382345252,29856905399157254167244872430817829,212690516020829156466243086382749717030,28558900518836120564490371102413351,297767842154857183824535649307485180456,25962752021863252519134941309997610,29856974723799896564157659196330540,34401432955729326045929113350574640,180786690877146625427060645501893612082,180786690857339584945564070951157764662,36348613611995263976402144514282040,22068687851214777970012093631697465,3248480403915305045320213467709,348928272010818129802198241841128772162,30830530399283615051696364278157892,3049094187148236516265884678856758157972037,40242806545342526317202417183527497,88431287059663199562113333663126607758584455467594,4437086614293658086717048525391,19148842992262549350840910433325650,2989209138729811890613515496896480644371028,271182714529760371142984030935738749532,26611551472501694385977413647635040,52093929536524157817450,244591987919657471765212080543328801387,359588708360514027078129786800073282156,138253991962742876746046859520825102958,289791500535351403848500148974770360950,26449272401930184010181749831209591,236968727547448260767086522290024252662352056466834517009813836412,289791500574969112473386972039515607679,289791500574969112473386983034631885440,446104400660633770826764929,40891873363220765341772897511543432,36348583901434321181318742463746698,200727545634048443732645679314963468941,7400923369115981050262534844500032091759692650620798788935593362395795,36348613544293647100473241506714260,383589347558313414523857247619236953144710258435346368362185306039163211223713,281816538773349146078086733716388057763,329668746621658110463587248389175546534,30830530399283615249872344632398505,212690515951494842859704873955001111210,329669314529122173022133540928552866475,26936109645077081469344695127151278,353584464743682867896637870471059149487,3644650234838872628229469377204,289791500624483086086589599843102626486,2700778631159290431109806842722149849273024,35375028196935940409237765856301764,25962682755250377395114879172907720,40242836246231619959664587495084745,289786957275600183955413381805773591243,3288119872614595078127415235280,5715926698200338670644594747298715503317119386968756673237875554521813,26936099727048771907200412662764247,4437086614293820233901189403352,180789044280397931634582743388680098522,249905248999747460172139049569671025371,4437082995780556760633517314791,2308629782568744379888528690664498496017135,30505942510100884899502292956058353,51026487198542791141874726225649425525028707017680995911308018,281816538684202956582497904731738084083,281811994919364948582176132473665360629,354245183993957793293813470082250150651,25962128092829455029901055595909885,28558900489821015504066916299674367,34401432955729326045929121403638531,521084514452082658616742666,30506011840789780320504644432990989,4437082995780556760637812773647,36348613544294680064089377620136721,29857420400348812579478538015904530,2363089588220248940670215546282897835627284,181246186805370930926867942350519935138283427992344,334986226591504509679208982508139221786,92814899745814746227414344043759230028948877284123,36348613544294975410161736666747677,4437086614293820249295156974367,3486190280671449630956797825825,26286993318060046896767398479762210,289791500822568000662839593871653606179,289788985605692233279457030375621661476,92814542933886252825460944645216400648388741108517,40891873363218994328232227413594920,4991683760158820860555331113770,281815158975264327168581900466495165228,29856974723800044570442618959860525,24503517952944069847036332861756206,4912455596463658604682418623281,289792230989302851790598324310127547186,212690516020814649356425727430185980723,2177923469780758495919401224712934495097655,30506011840787713942842035893080889,281811021314183953288591506789509632826,30505942512520360158487805540700987,3169243775968373949579543352127,34401264523347253393620483181908801,271180767418438420582623331999615292228,3644646608061341673967591002949,351586728002387961548005855961689461575,51026217449394218335846633311277108546785421532769620854772555,265865153450081387399248813215248290638,4912447133983083493446827643728,265862394705648344612942549387177366356,51026217428439573146002499201679733773992767201514925554864981,265862475835275876673440246468148990807,33103002145452433817909320525550425,4912451970867007552095396336477,30505942510100885079679265815663454,3486156430010504537808870347615,2341300881452504015382672551962631566988128,2308641080357651632479820136886931633214305,3486193907448872446047034544995,44785739436860976929011275919659877,218001829662727834746766376423557010279,271180037271470711399096540311254209385,25152634298079348982949338453578602,2177924133907869592566920800272141586535275,4536115777825355249546074100588,54455112777958980424557,19148456740462739592814643741037423,1426203646406363384273394832240,23853123972656866553195402505589618,36835133924360283479665662222242675,26936753379942138965160792841163637,26936753379942138965160789619938168,4437010451524300507314308256633,3169277634155644652601455580026,4437086614293658086721343984507,4912451969686361943163406816124,3644632100508784434046025896829,3486193907448854431648526537598,3723874771756197649870732563327,32453915507237153225034192329905024,5308427139790646515001352917889,5199430377267353556949168984962,5427395123654208079483262866307,5516497788721093635854842368900,5159874335076400882013458011013,3486193907448746321066601747335,3486193907448872443848012632968,3486190280671323510374143103881,36348613544294975211994556972962699,2693952182761000181303219721100,24502874146737336648951355551454093,25962752094399687139728229582410638,29856905399157844589160423312757647,20608176085500112393617511238833040,92815613549338165932336335350618446767886352454545,180786690887050145741343654714395562898,180786690877146625427060645501893743507,163707095806951563424863613256323665909027014185876,13756440327261171769061206402216927715611062582588363510677,1484759985806680734566151157740958848232116842340291478,1287211731689061386545984753071077159515751818330379160,993848156205877428237179536917616913653569662451258265,6228801275882200743690446835974732230513429291060546179994,923179082629305999659778346692471475205509451836055863107735786395,1287211731688832716795413882423629771671471279035388828,904032306555553959089378864881746533872071292051985309,904032306555553959086863776766251526758219632680899486,107672401642208914133645998553317784974322143137744179550032799,528338069369770433664979872,513830959534394883568505761,26773830569670458164952863059579810,21905774932368840270103697900540835,40242836246231619833440647257559973,26936159162678652884555691091956647,33103021952493062383989320865026985,29856905399157844589200000361730988,30505982130226771309921205776716718,281815159450642974103518793608595772335,7563155343275210336960400138174705560719339478105752568430929575678896,180786690887057399443330880924664697777,307098004867506436405859251,890299925579738155510380265410053210177052522265915014521717265334,28558900518836120600516969098122169,244591987919657471765518364900140159930,18912017503074834491123397641775624511743595451,244591987919657472651088220817162933180,218001829732062149387475325835924345789,307092691088311704374088642,17841979204617657298638775233275686970899043267,40891873368057206489985558176895940,40242806545342526425350395924059077,70713415545556420663397314552393241745623723355180660703007688,36348583891762914426227926929806282,13045727517036719166927110706241671148081301497456006075340,307102727270154442511881165,307099775863050291858772942,307102727774482833986687951,307104498661913910103643088,307102727270018103070036945,4714380351965818014954951185362,4595504256057592754539315237843,4595523601084369933855957095380,307092691016236518150116309,307092691304484486487872470,305743048296184748529609084819342758871,305743048296184749415160886748458128344,36672854840489556052283616873845721,329669152269852600904850143745189221338,2177975979803427210865569337747048438961115,1807748759076165208798209970723389540045789,329669314657878821866795643338291024862,2700651025677343301486909396623889470460895,2177975977045039327526787134915103917872096,168831104307700759727837183830066074593,20874880575547414970385821187431878200146662370,12132988410529487845262913324741374078703899619,2700651025677343301484253065477275295028196,329669314657878817292039203427992343525,40242766921589124758391021220959206,102286267367,281815159004974887521045105129060307945,36348613616830967416990247798215658,25962752089563983915312908680467435,281811021304280432974074240026029593580,2989209140271225485962591061879407082083309,2700649695394573055267944451334757364929518,30830500683885788332490530710000623,26936278024267008336379222115619824,3169272794910591327533938545650,66696020751470984332238641286424865389959195665997090630243315,329668097554835392978500526735466337268,30830530399284353119635293014463477,2700651025677343301479678218842227146626039,29856974723800044570458016686969848,29856826164950110498593756130219002,3941850151993125098955074540541,4437082992238781898485578634238,25962752021863400147132925538178047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 409248366000177549576975549715210812378185680915914376559815767057881416554714966267115584263005199172261891050834871085818813727301346127825151499146373232716279165114559131888631643250360918809273300234588591859246240700275545449975837881411816485688967137898550310235075351507420661747734853764750723809547789386166619434795762682162432445571381081423039939014918884506827487157975253399571039822785197962360999422178914878583524442237461163235064413177434660899291159593280723606224869272782999763930027691170041271191204838094865621506814527931023547873723659667024216611376449529157064054870463118102415677576888040563025992214206260181808228619412066054502626812645920507838884398216341001942645388566286919965489578818790014840138575688067890909194758480404849203102226812400448469501987005353789742506712648472519258648622838896489454501181519466886996244146686544958502759164162897659233568192777894525233896131035371450000691241058217160750658525344822576513104513480679112259220513258739935654736181080272708380921058275773117818123055071224680785753176981787496407310122805449269321955804683825920002711658435822701937254199963304045864978868011816481534595142321833978453326472623679884018495798915121758494519847072431934315629246782720034924332876470100415416063080857222700759421783384374307774611773594054995276693637948681638035313748596245180338175995595045968010946775392658635216387315034549798718749176604575265359832201794126471780486531616247607425906210555721353884607401008005056752853439480655570947774511629956856019219855783433627594808884098797486793480874597574206609911910018928674117059026415881128918208282384938742410407310011861114373394354295674464834563995646220762179321548631769447848787721265745613992611438801946128654115975869737591816513801179453380876510258879911062468543509219218255432665160517043274794674288585013309076345872150773902878531701196643895330542012649673987918527233149491057733339210453604154065827565602404013240866791870305939410896844970879867559978994473964971828587974673642588076554787608233147448882830857312413001893120006320181414134919456028465015309308218262902402073168381825497507254203472883454123726734719808791013710467391191911041568989585649237368416683666308551900720565249410918021626288142497693215664384387336587589749234178464619098180513904016749984549850061423096949206398190470254464794206953197882726885393573133243382725531597686774617594634942171593853251768047440358021942259536018880967991438359706691901082564009483077326228933377627501531267564672649959369620497529561072737290322846417283111903475868222809108185209139705135307690327920128945758342559443841584443756574949307064823585705650000168840609270168497342169259661909192960466856458896775615053601171626320162991330433962317207104534926803717499941045772455182012877054098893735749113318470678508911843547060774108679208125544621563645628740657571299789285055535561255712165069983120355399818825663448125218123718974948355618561480504202468951454975722681044873439425308837373643717596502863592141575779030364963568681758697975653731795469392288992488044228365945144845569848040894929807513889041340156173484818214853429955613453128809434311319294653563841149913777798139083508295000839365459539592330199575975934429229133402250726248308384303892531622177674383293247364418193187148263463877127615467623241135386311734777550656767257950241328038031216901652898569055890881069899585321202418944678123126658593448014892409289348633608656246202237178624518056764778509715566955238934227179710728237063452608954498406276428800310771997583449323816097014356860984236553679718531667415627382676926985667348638606750299705504059669819920241800433664283104144119408336244939707043022536439393712263202886107350905667591615710651288165654270681117583176730917745915426581078679858974716500157371342084247978160782997479563697063271597741625800980365552732572687443888999754013464866118232900424916437078362153587769403165839110276399966713195954971410492007068253761997731956516970381007914840796002980368962791104722710285288182390719418)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33103358707245695955364507380618242,40242766921588976751985115715245060,40242766921588977184368063338157061,6228819238102832830536411898198665575206750208203872375819,156867321842132405853503949265734341648,2373964665282911193225364101751031268512786,3644646608061215570974169535508,20609265654097761733460954863506453,20609265654098647285262883978875926,30506011845625926320794541882053656,289791906470760073696248072816679326745,34400878286054996354726196572099611,44715231907040337171486,18824324433768419273541641257096224,2983764625646537625490406682335682154566692,289791500822561956476607513468725761067,18912333322331019187153329552600999529664484397,34401353679209778997006357381780528,168826073289571400750814541487950697524,20608195960251656454001572108047413,33103031852386599208192030580413495,24621405751618486074931022498574361195305702456,16415090826825213277970147000060749493430129723,168830779452394766372252842492775633984,353584464723875827563219733036420633668,20608829787971539804516355685749830,35421207493800379323464,2700649696368217847928561936258042662622281,212690515951475500046591039888205812810,2703769857682865580741826778188,20609424062054540361864514261914703,3486190284213278529707221980241,20609423996770627479161275710739543,2248356640289046589891889730650,3763488853013203693685460866139,34400759436557670040780546606634076,4912455596463820780448492328029,3169281252668854067275066938462,329669314657878820981351927800232547423,329669152269845343660619731597900780640,29856974723800044570442618154554467,3486190284213278512113425323109,25962722379003040994113323095037031,8632008733588430256762367499071440642333503468821244449897,1484768762309636777781486467820033495605395628194272364,5715926698200338769422375247999434815471060488991505400846715763037293,494488146420560816773207150,2060145019929749903983484867695,329669152349084389163555709875080533104,110282352043646277457852979897662430396886672847824352720458865,8632008733588430256761036486154271454918305930319716422770,307095494705147545383900295,20609433957118720308205377103205514,348930787247542048227791371861170951307,426761587546799704031466638,29937599234316129165530361137042575,220665883629064880959728941110247462033,21294430418506025786934206514259845263562551551954648928949394,271179956122050645967460099145922778261,20527908200861723461599677814281367,168830779254309850024845203590966678681,5575845155422740840650362278268260064319083680,140913745681813451726148126357649233061,3763488853012987520906568307881,19473014850163799940082901797344427,1069699889406013868998261839023,134831242798593198850035110392935510854925107664065,30506011845625926320794541882086598,137394892148245466316869732586806952464659808130251,33103031856012343342865699922678989,28558870808275177769406969051878609,23853213104339695100575195242534098,2700649696043699324495347059436044650157268,4912451969686253803995791791317,2015865205591647052364411136091317628068429446899275917414993097274631425255118043,28052054064977429105456262200080565906990805029090219238061826520972006622,447606166437992490392351740450328299844841674001001433064397706465,1053712000310917602589583226000316106597838566061872359,3169243775968500065764688532713,36348613611995264138558119378982125,2015838965483252979420170494325955854148586923985504904908794974160318153950860533,3486185444968009018660230829306,13462201170259309987888758251162808012837767981965888591100,28558900523671824005096066573964550,28558900489821458279985485124506887,25962752060549764190503218990454025,30506011840787713978870835596465418,290370052970161854091564477485846026588871671232435468,3248480404210452950499029423374,281815158975264327168581900465689859343,26936753373896624423361110571652370,340967589768467038818284675020812653844,2608810260431237726641259186287020928877830080221006296644712836339163783638390039,244591987850332830451106925424691025178,244591987771101040273813874835413439771,26936109630568790988305223232165150,25963197756447100751516811624715556,40891873363218994328232226607895845,28558900489821015450023733389202729,43486684641930401233451228752942379,26611719851690145459447255248672044,13045727517036719101590237639160722680409099958580824577334,36348613611995264102502930590766393,13732668690003615902810059699139143446690659744077180900668,405319139170230649360880677594419670300630293071928242235258123999740930037059,200727545634010967032489831789606671685,121319354978374359577964099074269142554329829446983,281816538654496022417107622021683221837,181245115454922399173920214842192416816532108350799,46825518616197769787405677231235006635960620501555098592421988085984073045,40891804032533788688447361241617750,36348613544294089822331009730647384,4745496987223966149690735774050243684524228774131854055501530308646236,30114510195244574940228041854359244801849278142476793323888165114820477756198612112736,30113250370979967816701276252607834188360383412009356111584197204350610757697056019809,26611551472499923282298785941788005,252563705030939839641123597313348867430,29856974723799896870402433857525095,13437681243433180350037854417710263952633941105747769562477,366887454814187672286943430155610658164,311059148824479106845913728542248146293,3268310416200443119517873313143,26936278010965872715445920715904376,271180037251692686023308927341597300092,903463962038307803116021717432368474117152612351711720632767747453,40242766921589124326005875112580479,40891873363220765341770686139241856,30506011840787714267134194681091457,30830500654868174100515509490849155,42269740065711301152138375696881028,310731423766811961808786821,3248480405686282557185776162182,26936278010965872715395334322427271,2221528797427796945896215346076442461738377,26936109651122743585088175274857870,993848156205877428237341806108847068824440280237315474,307095643360067401065305491,29856945013238511299404872841336212,36348464991490261110485553246934421,40242806535669791144319127806842262,2983764625483357318853965476566567692899735,307102727774482833988261272,4437082994599965177304870327706,2700649696043699331752591019693786949096859,163707095806951560260609619291902027224344964634014,212690516020800142246590349681066218912,30505942512518736718875538816243106,32373003811553373743090387130619299,3169277632975053031883506980261,30505942508891959097928450569901478,2020950569119281624592320395447563986580041813644757088433298589522200206070159752621995595180,310731423910927149884642733,36348583901434321289405133520410031,877076629774086410166747934271788569830662515753605264844727096755,307102136325647616044307892,2765983910492469977372519177191936145364406,34238985495089327422093532638320065,307103908510236331661465026,30506011840787714159045607016863173,83086567452888800942807197020423886279,3723874771756197669667310638536,26611551472500956390102677898499530,38875111319353596861430812982043660567047992697427965274937500419932394955,484816739863643783375558092,2177975977126149143183106119928233918469581,1481077686832242582297137764856648096290254,265866208472098048201201292958958622159,265866208145281879158458834663489672656,265866208135380777285984715885200807377,180795615781165130381827477201077147090,180795615781165130381827477201077933523,3763492480380742175149576852948,180795615781165130528878979239771379157,265866208145285504607391823870806201814,265866208145285501951060677256630769111,265866208145285504607427861463918187992,180795615781165130528878939657352779225,180795615781165130528878979240308381146,1481077684479304749297151660751038913451483,265866207828353509080889492815659668956,1481077684479304745669488776206011840337373,2177975977126149154066095133882093396301278,2177975977126485881012253902192330083407327,1481077684479304749296266217035495486232032,2177975977045019515651488452186304391157217,2177975979803763948694274758441337442801122,1481077684479304748087340397420871680398819,17841979182685151959473843576098289951919576548,1481077684479304748087340397420871680267749,33184131783868959159153752777823718,17841979204620172317440510586376062530946078183,1366734840804053956537292051786639048021480,36347989618888102773586939058099689,1481077684479304745669488776206011840304618,265866208145285503574410193336183297515,265865964756390814444975775839269262828,1481077684479304769848595464308954040309229,1481077684479304745669488776206007008499182,2177975974530000713914806681774884963784175,1344019569313473631634535784629762345552168462055904752,45191149905758627779569257373930993,134470283622853598205973222665727500704411877905906,760349891013496713358481612170721859339046332064011763,265859798557219077198984157954478446068,11329464629925234794331211850185091446994998773,181245115454917081531463333616272491819670736999926,1287211731688800043706501192386340149510800085582353911,7405832684533175538882265945816686519834525406558329181688,7405832684533175538882265946113813892141415068894591653369,7405832684533175538882265945806796299917903458316996318714,41657524977319447509379147341180510025884494829051,181244044937473800445998296173915076438564757050876,1484768762309598666156066417899413068431082514847897085,1287211731688925273599216377685689891085294655686055422,15701532284778240906555173642831264095823861247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 453292381469912930668425286706779928695004625012706683776375382434765697150802980684894399718313489117470761253167987794443694831508531622309950121491981843049844788672190017810429409783102404276808510747426159785210686004499219196250486339855497640033116797921525360207349242898019834564806476896541384741563519176445073060130762414532450156561827892001882575054076601676538689102082548267929861957530966327254118710583957342845558173161090314456937555620772338650699969298532406371926493315788749957228124435222146567762799688651600633444028576187003570886376854581811335900238279660063708339023976003804717772424641440219710923096504861461740522847823988183120465211585605514677429482817189768939942023895569893318191212096336551863924497901403762197800940764294125960072991225899829329068587207992135217164904991277926732092509362545458510814009761321873490059446794641390239471803308151354323443118925746187257109924284238746079458617466706847402826665364487888748361319732743386078586584758516723396155210986268570489500292045068771525543315687409741147611571461974968591044626045596793405066788537041566127537768598903810277102169725351180731674230366305618875111892090808724281223987041729844661929999306103554847948880042291736463673577082345572940204601056353988591951701522020391918803683948924368536181399701524019453153096095038862269021163155008358498366912604010888061418867830119787599043528658471973663346021926452980808361495184642594397730746552824055689240308350985998347249466328593675539199798832430517988641403991928474656039190850244719764678412242639808899445799659751903851550059468725597996955807834120782439692285840512980033010966168223099033823133120596422541573719874446747317044513437984752512787597438221363328071653388744702363361873718898869430216142164827896240374424382111885917561656640384877159399035351785702334065416617732641289160053933371722276951025868980941301364413082181619748060734832528617788351817348077066391585802412994179966095971029338236431685644947076110584676853327569326334605555282977048357466129964787336832116295966716568818256708945796181619851251139306824771378435736543894125201529940749780584864632060929775043107065506389233916815249781142369994717426515569843238649347920994187092689023086487032542671233121532868906100851518113768830721360940493659158480791001039646031660812765287866406942776808946728949032683971042649017876885895173466426066620219705893250364242686362762263979458049122182243692163855232033456562308419522027335688855903192976208471232055265963870776588630238884823623211208988391016354773480026277399657199491688317635009921946753769109475578864909853620492613986558340598473744497054791671722650478433611130033458939052586476488506884588631249465496466264231078357250473800355487121898300685380482806361692455690785187873000733422800800791477765184262458291723618355644459833264580449070046887640807509567042236102728484528028868304006207244502231263354174727520132856121452977614408949440259332550150768244146692184090137720489506451330283594483867131808519574355343303787854162186475957245539985705266087247826080648456742849473657851004700834792950209690021874904853738892092777271099858247328789945510331684115879778189429671759256881685328710814736473480195858141813352277140137218254362836810053091773842594622634822905479460435435791090202330832337516099949229763731820513471044510886163611258467944274655496910416940291332757215882982694405479439878139059939665295159285368580907317042571543483137060777000476826052555115662628212920364727430573213502143613508196093013886081582314066756117393840767340439265694648901509630735370941920606594801138519725542357892657755697012502890285553820422937661045376729003906169302661344491643531856279678697780425658408556979821518594672431554379816459714449700154105306337088960583797731234757313695843701094333798009265905690784561134054583538071528694449143334946459880999562623957118864561278205827786845818828541398416)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3676087670317941276883305890424712500225741958757395103478385048442012646161782275,3666970733818021145562562804192063223930962616628783347637881892083204,2177975974448871086384074403722880487003658,22124517204281469781004442167215627727972865547,5716166946284836228299568360838966575359709739532613703097708374922765,21294430418506025786934206514259845258726553107556761010804239,194385427414638031679541371719454257294722452231696,46825518616202190044013896758581878572551238294080701093365753272395568657,2015938483476255840686787002671927685773609157018418320343809568476530622177842706,1882446482657338026139178366816057902727097392861312308805524199548304129651742227,2608810272578527027584263306826886589462621477091987492028889359395787767044740628,2177975977126178853743753803146270494692886,4991683760158784831758849021463,1481077688455003743082400372443058979214873,2308641084900911383697794528023898035066399,70912369782674520672795664063962204208562488434187041088050720,307103908510306700405642785,1481077684479304748087930711245622452917796,310731423911032703000909350,30830530399283614961624373072926247,168831509619151379345428367351652226600,168832483650184956488653570873191503402,2765985240126113954361425273305159337645611,30506011840787714231105397662062124,3723878398533854687323548718639,92814632022528848430219912208713089200793873552944,168832483650184955307989907957052544561,30506011840787714267134197097010738,26936109651120529921753928060540468,99638790519293079586156142563221214833145292572265894124721719,2700649695394573055270453172491188753536568,121319355060043456867103959883122723962839407629882,170161792300235685547916077430778271291,20771703161649864030567636884461116,20609434039329218375412041507608125,20771703161649863904442656183227966,168832483729413119445693853415784781376,20608839766453373506935746203686465,170161792300235683924530541357550212674,170161792300224804034947925058045023812,20771703161648535594745362510714437,22123722309989984618660947340798383378421683782,1269191417214487788624248155569015771167380030853748295,1484759985717521313234981093504318798254435116671833674,170161792300233266072891312099200800331,168832483650184955307989892561742272076,12163153803728908424166984909817487608299441438798980060749,20609434019986405063410793135937102,168827615366794498249554919916717413967,170161792854836450810939244587658450512,1484759985717521313234981093504318797822089552444266065,170161792854836450515575138034594551378,170161792300228430812406762348499375699,20609434039329218483498430685451860,168832483729413120331137568951964210773,1269191417214487762702679437012473707062464680920618582,2700649696043699324495494327143859666949719,40891804031323239249105072918664792,281815159004974888111431009471082796634,329669152269845343808517943360749442651,2221528797671473092243369270112294766646876,168832159131631298061980874897191016029,20609394367216569864181315249509982,20609394367216570152444676750055007,4912447133983029388669789574752,24978190467495476760430668757238696766329656929,28558900523671823951052871851021922,8190464362528310432706339122309323043220318042576138638947,289791906777763158809924283651164083812,168822178442924711469954433257506346598,6228819238101226817498076775971269409535033403156736087655,28558900489820572638087370983249547,4660897660061107886392727411191604198695595942776776536621653065215538618694895422725959122571095226760402751,16415156161039662098155134624676857164296787873,29856905399157844589162622336014249,402582038136814802204465068,8478123468587397671307431145671113911180842998460979122257055113285150076011808272326048895571899,568963797081517736446741354422006554258174477122402513080301422986834166957508837077617636791392145610739,55467842586212536635622693503210442098309549821856462806521893897591796549388489971104522977630228058611346675707,332930308125987710374727059481910708614170656591856611165618095281407647553535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 207387311395615272163846003971395828702486990803548920438527044211052055513275084799019090953090505070275464363260941148680509981877535275060225854664201110753515489238079019233310298599394100992868460841427650980573924693818827476202958624602297460391448450612666500359288887416473732861170300061011002964023669125122973329972657514490176762382135369437656562082316553552873063252468925075181628814862488245853300382810107259972417742100775310230357687718029455928875615546731559066225358461484068763867676143095404001434238733055909276185844653303406011802866978853605420427917090867217955676947987569968663519755005150322195189118389255264189235485044546786180477087994300160141492503821855186295395252817650833177582170663248200677385321950915985093309095127823129696184001439378639641629324986281348295794215552644666519504399423249039257605818116707192757449497542814970159454437787475897998089914254055776867607951037391477421951425182618068861819532754269634401960605162459365383775234992915480556082037212481121422558885629604931752055810649812326159773621491478886295213840707923060955547556255802668963272306106546660529757257940167582539694319901664615236683012811612032472466990765731269091517736580458569736207089527339022849222295421768504889897496295912764001588287724507939988832049343434273182477354951965335192894970456006710429644325838735400326039388945159176412976692223382106920365349114346187273854745401704281084475236056840526692679919735072987024120907241816861064439125168257255868240245425447133507286641884740731731324495923733881548945993679033223717490230693304021341566906944928020266509633638209789488853428675894802915414076714841115444811754490091273994694380963348317977265700853529234339208916143105546265108104981324480993432479035462637134800723062437006898958543191713990327588656202887178239456649149834054233561903707678672866921635583007744733674390016831894767968976916412347734620412114074659786843215783962589317120243540238315046756037791622578432250015569473580340132154386356118478233926934516553883727499083386184515311705027684275746479320909800708621851637236510593357284758821969084077339655759408577164113872915098806807882599620557903263712517623872177207115072643163766189876202091188420081372741672561424019887421365518139432929143952856160168648463243716204294736488333610954591839141750943438344203098689553601330698632768373020182032117510326517649814665110125911647923944117663387368461972508588587343646427171514674043998576047747782737793066571060908634072787327828557179329433838435107715344853630511288560258130801804334173973977100389373004517582234973764936592753132491330858951875082989475815823010199570003921875662420899932976666875781246263672664318006429897752448733530060493618676253717333114084283982005615749869526350413498511684309609262028802027957851127593530425759718984423211384481351370714157565307705587294560141768053909486665132172322576535909544004621754241728771135620184986857151277734594645963832797360723570092901838876344072272101096433542565488080802732323609683593683378488430426507444722179754823542494647591498059126807548148722068051142819564975501110945811017614954193769742)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8478221253774110272788183344271343222950311804664539170156665184606432365944961452939534164662406,307095052920141854283798663,92814632022528848835937444639982115939897152379017,307103317637965220652390538,20609156682729027359416502955415691,11330145279740460148913507429269400848244349070,6228813244119153518723571763990166960690552828405149964433,168825992159932977289641647120147552405,5070913132336810586925625677974,307103908510372671103309975,20608176126610970003109259564554392,307099775971259828219549849,307099775863050291860347034,310731423947017519554762907,4714346501600092768025738385564,307104203189646202951800989,307103908510341884777732254,307104203478081088803182752,20608176126610970003109259566520481,20608195960244572039478378723547298,168822179037210885203546641310210332835,159315008614364776814984670153079013907062977075364,353595255054926325077339456348680689829,351601413061248951267983745758260172966,348942957069679119522176131637699483815,3424326295380596937327513257248379833487334138752401434871105872337064,354259869052722055960056830256759281834,24978217690749282104798729103309200132855961772,168822341306396070434471533604112439469,168822341306323533999850955709540112558,882052316067471118978796049465935454518258022387630553625305094319,307104202613185450648377520,1383022527774171017657032975475254538279089,168832158656251441906094482933015255218,7400923368713731614709378783175899446572966125968778487310688718821555,20608176126610527281251490535315636,168822178829197067003466924690212296885,2896652329410025795392390758504330125449398,329669152269852600905210493288031590583,2902096847280285339061036495735504072972472,20608176118145094614493343409150137,329669152349084386507224563260906674362,20608176147164036831871297804343483,1053712000310917602589583295332211861532859336089835708,2744207168643302652970964867352880840841405,168831509619130825835247166616778971326,1053712000310917601258570378163024446335320834561808575,20608195960244572021466178969311424,134469480354989264849992493024261618585980439107777,1383022527611862194212028526121580370073794,168822179037210885203528626911700850883,20608176152002101996229548218816708,2896652329410025792974539155303876848064709,20608641670655512716736332339747014,20608710943309770149683607255816391,11329464645880271367343191649681206351823444168,417983469433201189500738309209327491455913356622196792773176301769,7185243770265250372906869105723863181196156753656882520368136868436170,20608176118145094740609528554330315,229790830402507083268942671727552591889209152477005361205084675974631774066893,168825992159932983782949604261438167247,6228439051099045391908450788205169350808774122068548622545,1592451458994610014725722525000069530260699685074311378,168822178997576255454540394531813333203,20608176126610822429156669351270612,168822341306391234731247133676910581973,20608176126612298258763356098009304,168822178829197065232363246062506449113,20609315139056564717343308580264154,168832158656258695461012155314900703451,1383022527774170988642813322738552854780124,20608176152002101293575647372777693,168822341306362220511522323987220568286,168831509619130825835373284998531389663,168831509619140497832099894008882272480,4745496987223966149691467729147270787869638224675884002580452503296225,2700649695394325450334978290590227768940770,3298179350409077466809254385891,13143442065968288263338991436338907566427367354813471856868,168831509619140497832226012390634690789,40891873363220322493805533695613158,2308641085631078129429254663285999081363687,3005542693883519678401280489256662230505704,168831509619151379788204296896264411370,8656295139486635824315876960932886255928038138935358101739,168831509619130825835247124834797263084,1053712000310917601258570378163024446335320839930943726,6686488073646421986717178201499990810653981098848483578769409739102458,23594858167529844208449983543747379276386769148,168831509767683628188111388791127152895,1393965407066820202623444191013989466020097,307088411101316262975019266,318456296432045259344935449052938759519124610990533406919774759222530589956359,250676653395895940055003613489916134766570007351413783359214177443610098170038540146317582,40891873363220765341790477348542735,10691449243701045102057919208146270109123060279949664983313,20608354416571813961219041644517650,20608988302330026630411814737287443,168828832142977017508632364917365152020,20608988302330026666449407849273622,20608354416571813961179459225917719,168825992318389304531473313592840034584,20608354416571813961219042181519641,168823639380556304545369207983657195802,20608671370334500128080759590754587,168823639380552676882484662956584081692,168828832142987900497646318776842983709,20609315114873620439880902889707807,20608988298704577697422607420758304,16414731488647610877392913737811381475232192801,904025729798185970027545319642005324395290998866385187,20608978397602705223303829131893028,20608522789722129748998013470513445,168823639380556303659925492440229976358,20608354416571666909717002950285607,904025729798185970027545012624413100883680421271050536,168828751013349485890964622987837839657,168831509757782528677270878020889483562,168823639380555094734105877816424143147,1383023860653446245268957979600747135244588,20608354416571666909717002951072045,1383022528828856267482584420665419450554670,168823639380555094734105877816424012079,51023814152115904278412141038916069520195597462074984788760880,1383045795673804211935968257373326161746225,697744958276300775172881651186248960754707614787543020463368706354,38874059575329553734849660253397373836127152463145649909469842115137739059,168823639380552676882484662956584048948,1383045793158508087451970493742538407582005,20608988302328993648781280114383158,181237533119875829504031061804094809204122590910775,1383074374157041301282798472714684022495544,5716005686838218720168941463921577314522042168649647071932158824618297,168823639380576855989172765898784053562,168823639380552676882484662951752243515,168826235994547749209194211568410466620,168826154864920218476916159563933686077,168827615079550089794080900003722959166,168823639380555095324419702567196662079,168828832172687578156315582953941375296,1383045795673824023811267264422906675337537,168826235865795940937318631181648402754,168828832142987899464394432657194752323,1802304237391812225147409764516029213546820,1252389994361172439335977674201381329803590,152879637983541557536003960001718753607,10397210101682741972688929537595674597026014471187841161553,697745360550414893850430603952061469267223622232839432466281797974,168822341306362220511594396975226198359,168831509450770976507632442739706567002,51026438095824105625448861354554719879647861308831007867017567,2373978623799004117017057022099366553983329,11329720558159832536891078458648250420499290467,5716005686837262433971975089512894176533363636137919216295926349371749,92813070812446681102408591106073463004767216474473,28558900489820572638091769029826923,1383023860653188716259067995401524303370608,3424120583003075609473720591566590954575812023204883349710486659766641,216020157491090805178060895987603446130,20608661482531844561178090206140787,307098003750571934491220340,168831509421015682947571661931856042358,3005542694289365975941809600739258006444407,5001584849780512965636925626746,3424323005777724720142890842726369551067854087699760946456923112479144,2608795798568787946224576934161374399415398283155717107861677157785639611377129933,6228807261826639692134781738761914812782344851883750332919,220669048507003593295762152245472827896,16822625440720318769656996448765392333748270705934301775270868750448720408248057221157769322961407]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 496900361134376250159042978790904638180877638737535018236156488114161271763219776698046548034815254513737932308361800422946346908165812932834719158928569720956155553085526112730881371099125526055957637281695273186344314189942698470738954798896678405603427565965649550584296242779310173267978849451052524264226233694624759309393549974905986980114490095050685729070377002710637071722022276255099809706452768666085428292892615401880922239018668293139195526645977094668652484082390786131649968282895987595587017988629185410467733426169813015289396992455827288889113093304976609205928767465694986249152411808696253718992049816876532069857733733921907772989286817309974949815298395843125423958214614102339692961078902576591466088228147097348845400623105208829541994000444410080995885298696969666476910643784418423500289408202740848867881844471280111750059671915022815659016756120772653097199715635743035143343270084479508348823219026139462168332343769288070465270591522139151395236019766181209845199742690881747444063041076525127179213606193636900901222154144657649698157034634068934972650213269555837702367129775854214697327994477953626585869741803907916285095319751016648896739130796821076104087774575388641073499781739922895016906593186826749870793500884753058249012578379569977430670697692951008325856046518702147896985588351108560332561069192564163069198033943358055583100179267479193489619310776092240129958734259173610352819465707249316309607532093910363539502385590905212340970409322788105552216213453774714610355561863282787182204308982948947806734025898628545313494719183485483106316178289428766576338385056448633858198472725792494949409764179120034507898714965029033939966399034120420702076591107962911303566278221315679495977794602522308212114083749995792148408493778637047549896693646152485050026606423027878671160935849401493975803476521913194555154728076015116437428277194369583428938319126357689099738375793442283640086648338290078209389469631313112802528916823880860577442178190105211880100926499001515352432910785302172708344480771216060763770122102442159492368897414662271597985134309865605015984512127948816840809925358222316549125010545997936094208381246341800852501459325776318175541743831742369335220569944818629953525045118352977606021928920525696663479621609498030633866111604598641514265006126245688985885863599751871848783043281797927647759023408029624904929497952964394437717640123346422408975249456071502709211299468160040069293445838766508778198569545635598568921199125696039249894426365775447188190517451021951535279731695327344813487863294662756677011685817090384257841704280754428806965883323275625964844912754781402930682729736736803304399729744066267420741812672351141758746837414667757470147695459885041564579206479583036461246407142398610030138145406736488574333349396907651763718223735741010807757313443416587017219075634069414712276303464392009277288370845203450731919944800729122998606835987694702650881664674045779675749801877098978522447208389350102880166201979882513324325172546868282517173185154065946973246090636989870474511212948547748840806553178952435986097762878852931365985110874164061425010021230420256846857600649891283590666236429282160445204166712600665917987921442281506806416868174042065613846818560817699522269124243427278853043221377629287803026712450247553427461049855498825382179305488370652990583160117547022862801457096959303581883302072681265225593688185670637328523075004468886493626934458921336979827921057744720522258294879661974889373409326959612711710749646828)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [128983095350493317943826121997978807315475684497932,418008179416196223264572586352953484705093381946488133120045619764,115932833396581439728264655341016015317191503866290484714283293643396154123581732027223386272196303431,168823639380576856432200868437105580618,335650677646634563545425510319470844491,3424323006581291842946762690392834546057014908076197990330406012197571,831064975392311138784827375127092145941089091959178606286350850757,12383833160881864057938335202553369607882224342971752651507,334986226611317596708823576791092042498,110354703344505123294378090776612284353357055793925,69453588600580915814761525229795639470610231097943580593196306313554470593795657266623201227663580083,11330090843865131735537396742981179479553481694,69453588600580915814761525229795639470611235556823879618564147735015377579500491672871840197361376232,11330134405989542467056848269730431750177561579,62091298948454614824578090545508838416057147844607365066439588008376266768363574498318812665303589712082257660494058836495608643836971747777981164830924423733287935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16413341006436123083769799737104449549688399783204608450496869069499796766140743341723178018086456445670160072559472114678832355925893987956127320477720888318559122442791506309619134314903001395970513774442648334123291900866174181314492940677896948494429340168245773096382167839621364026865813906193978174077686215195341746244111991204090753859625549671828220396224023816429449576989312253758700660564612271984552725253727445050131523814541729289226756881017078421287205389100512607237244694569535592092724082188560647334688855673994296806068462619928738073729184678320061363299335894507853935708628156992879115985600021630430739146955163040235034104136450217642277499237121300929650398547781381403399641431223572320804990076785936889691540990078342835920318776077379144642169824455780523517055694046481767177223843325040069259106060018803276770589445893373662042934877587938613944062068786649488646548513177296113730122284166182892091267351262698564838007917377291059166391348059240114178585780348646221653876027628675147805249775865697988360348726562305969252816350730077992946235884101128827798253425718351443257128334810870609185252774027998310720243169212255352846108959080019402317445349688772476399630957813570674956216776726680408115877250213329031390026865697849408834423950246976750264414160699134445078553080669826984748691215595075638785493274673437312625228210611303398590151860778255222551448681493906887454596318469169367559562464021386977665694987154444960944022240410398994357532830650813618974836136068793468588424661984317587741540132082528643086514976778779878222701840898820264603295128412437438895151742985195460401778949262671914429791197173508960723612256250341093362109257177730608980140994487195752021042601881219952972699895217138091470918664884600114777791784305193700069216931241612574130041769673767551559415262725506410713286192208250840079695644321294232973163413775489140874360988181955492864668377179182900195771583709888272832965095613441741574263950307740830776792901726085265455191151053832824487318373671523266591883744072733203656007096752113285604812851627544404206181617523689274439986479547816857085714360151157209766848875239112786662113993152306980254728087099751984900383422787695692716304571486503691531602182040833859192837752700148569185441498505433515596823191661860297559313195980199662688151971136854936745256712370487846707835146099335831551258721177960115593901827647203155554503081725294608975460676269325504089064914776496004890808185307401027894246658564536326580830145801081241458005296224018315191747384216145773342146503295645466907512080727375765543055731599992274805251474817613942772829630839546101166515750929875606213987130182134248839038909303829980786431186634029652649768531774111494586169736646560105097993290295502296814906341788001844172364206768117143588992)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1034939119228436288457535583224827639320645199685358785292366762249726045334212346901942082834,1383024525267335172404412955387045039578387,20771703219685387786538046751448343,20609315193465016064791218317368600,20771703219685386651492388765572378,20771703219684059116484613705243931,20771703219685387660360289492081948,20609315186207180475580648375328029,1269191417214444235142902352633927101127765149913193758,170161792775660278157216205044736531744,8631775235682502554492838069133476768706957732738336038178,168831509757804289637406011715242827043,20609315193464425066342338506136868,20609315186207328373792411223989541,307092986236221281773493542,4660951425691793333644321721152589375370860737860715367372477348142730458556474803923421349341356359881432375,29856905399157254239346446127635768,168825992566018426641026379594749975865,20771703219685092566504891193171263,7405778802989523646504319063376823086936353555313031814474,307102727269976308743281995,1383045129923991381672505424235415378337100,168831510005392297199262103921676983629,220007841478542279850506846790506061134,34401264537855543892709534736850257,10397210098759738698027123701188304929084691411575657209172,87787281749,154930503462780046666989269149577330837511234657626,168822179037210889926075269159603182940,168828832479714846656648824990246378845,7185243770265029666610586684508984887403092149508891845142877611072867,168831509421055582518142249014265388389,21371818394589167087461247053433785886859100148160888318893872356956067580815140298086,168827615198400797522782963014339927399,10544329674337019611387624364530776240324843998968018279791,38874059623052399822379824327631300816852951428711986750974321538742984049,69453588596506843862092553057258748093791474775834650552935848130024570211673976263367392487880629725,1383067725177287323522155547484992893394399,4660951431434928659831292020866853955919004326875885209981206589276792180999620058743066837812437420746055161,87584352051735249428611396400067442325231061636118758408461823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 162846022375418033156763250483769927783583131441376228091518851515485703567827644732254717495790496579671076808290919541543896183178792300541302538681442565024807366937865889107999830906500623588060881161778092109636006044290092998911689907853824377852518824773584780622203882651140497852128581141478755596414731002701442226948565037846443251112899450135518134583005310701525426006391415124987056180270424803601037169235110496947630100173361154700711200789088936554059267559838138743781174705827337184591056004978486102000343403724282997741589414266331106235489819697692405713902645911099641956171379620547773407146526246821900764262253436882835450063732725560541180578281917569122092299023639437627376776947759766974182134722220555195149261679237855205641200117705967751753620054210012302488215576801591295695615617496808124249257782350224631908190567718709862864338097338925123529003979963444773671029677808881533327985764555366950323269641490705438829506835296233800070976223145584040980994550751766205052353637665238132842046937321891120177636244224036143763306350817547837246538760704691158358047460264682403513765390807194624812667236739000045269069425290985076271265373013826315329964410717566775560289009541620583172968713715494507844677686288851784709541224314387896324537001816740360730600698536038402932527835222930340110772904014738086544726435180780149371757461629365800769519015365952856844378485406056304270236116837882700747280201673609769003194239827625153317219446569107856426436347917069302994793309725679392834860619269297635854487783276237892142349731062402104951415785966093221420333293532444759600914944258576191570056723484973385982672248605264151884356522150268542433763491708777010306562529151587824375582663879312249349599517194103809343795667901645822405514331443165789310779521900563425015081391148081806528597417171649907238476788931477594193944616695743243931421426908113839847843336544658074217847669214748800951646339499609469989213792785476203519047464018826857168696576489998655063107936593763888887374170136918528789430697911906529187362469911137372427541868208278732995267619380538715385056394391077309697717676053320571727519237015150184696991244293309606531013816338378076115835113569256658162844641020115335722455157652282816755456128230452563765485673398864954782703503615031891420206985691632655136784366255255723065676905130422717522131656816848448424959563826040279741477880065211007514187270209814577276313385298119586795877871869600543082400082475146583245548635096188237945678527970020307075998154123174981839849165499529822959057181969587148470848531207451508139404305448386876289240838517569533299149308407362828238039844609332130639614500873622118607708423367962747736406860259731746656517061894968100984235364908434642597442468517693603008313940974621776846302045219338115023163244373409804885032242409764251079101469151356877467294493735323537324376178944492508593503848164250489)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20874880575547414960479874167072451362019483501,168823639380556299970306422137990258543,8478221260739913932636130527420572039986313058451526601141127356651217833025964335668022655164273,307102727270018103070105458,1383003253805824257179055980617340190728051,11329562655177312552502568871970011244117892982,23071653675281710767188875357653997093898273547072276007230600259594170672914710503292,289792312475454695394662446327171522430,204721720061820344604002128479174401920,289792312425955232286144716545143218049,204721720061820352868215542090207731586,2373978623799321053848582509299845710880643,2373978623393425262887359450031894218547076,3723869933544035894340945158021,1269190686240569088462273907387174343057663824191037318,110354703344505124673760226537823318404899173474183,904025732786807085754921760666114918401521459081420681,107672401863704970578466314632072199037873293748490055667752842,1053683500449524237608988992366606443573988357487730571,85173994207814318096889278468507514847290982044806344207769484,51023814152115904278412141038916069520195597624217766050504589,1125538959779220269032716903611609580590887500136980366,1383003253805507340901335606369778986622863,903463962038307803116021717432368474117152612351729735031277232023,92814899745814746227384633483554322722893718298521,2531869637588070595718740024508184168177563,307103758846492568337293212,4595504256056475595731928129438,307102727810516029052231583,4595523601084369654546985951137,36835133924359249272897684514316195,86383317089018388781880943717996020802930371140545404380389284,168831509619133244276695771281703182245,168828832162799775796238975584359161766,6228813244119153518729553289971199082118493859386843701160,10544329674337019437161722948406794553257613563100608765865,154930503386543503872192924235661788391209762824106,168827615198411680364168995834197188523,27602435865076188722656580229709834313333229907790355554588212908772141350124630491363786538729640378783157179430157542334385,4660951425691426206794472033234564213487332783315413757467095344351238594822406327580078866409915597065396146,30841751207374640689096528953671755782264056248107571574252528073161092043782752182201,6228603703146324860299847748482631449517543291294152138685,2896652339551280119654910368337110800342975,115932766634759377805948646788592840071467387880398068525949245448949664021936263912971295102782939077,418008580880991073283141789010826659569981981391341247747705413576,85173356608833662237187097138507655590321049128412127715139529,16414731501273816454340550629458054047541403595,760307501488701077077204390275833489060711672219541452,1269190686240258737650875147054068414605994410870579152,168825992566018425460470803080405327826,20608641670656545734404469738708948,69453588510921987506745849087904076478468744613575509598248461602109966232985402328725798933466554335,3424271989511110128184477381956905167505272234824420579240638800601057,4660951429520616885868642422211872140119169852225354600079578815639015742945167351125114737183545374258864108,2643558391729887294567305426548824583438983610270214195810893741214818709078427578827858828360585820173107515517152091872186902413857153127882945780664022105785969696042395160802545709555211711010529026852108393766463840255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2449430746674959316221460758096839805741328050249893970416978476663800973576178003715837911809802955756229666273456621200708839126853954855411782351272016025681102948954074915458158680590710565736717558919665282874525171073584187828742459310101343010743656402178148371843444919358249814130170779378939256855916274383235689279348522528603956550944777677826152848650178802021864794712445140842152093970947210843569800256045547447056170934617830021817284285931123966130828152226269367429736894667017608910992938129878518438854488259324840523583713105987452517333614198714713296374713391160175541030536687063899831890928910621241783083028771349676599331127066472558353540502107453721212406162586989560111818494525542438322823123960192787179557050641476002316772602663007041330534493894885155068385237091397767180090274827449916921724996187750776783460484804893877120295613384991244381002267751111779779506940790509845471985731016631931025094387016639479890358976841628921824132057756625786315922910111227762827732274902719879621911700292204722250896372819447926822604431753174170262535020237553338673591256918740940964586849576210027205914442003223795000769647313043091145846518930877751358514245233776810242848619465742881828021803902906055440948409764203034008603125044958866315188965917158107747138716031631777091610676496262150138975148867190638955945263640861635260091221671677128883810799405849551933782867309514836423869527014831547867847558182324642220595138817841875334842225766083117925319419660381391451062360694767992074781991966744623975203281831234147695208415474390377048391147077780377584371987907476856124207753384375958869309456631004952759197297489280351367275389194178284841972955491424897256917945410649764955967603033261904446618612857909924023874663902508746627290279414399265644344354759608707170266882536619725465769788388258806020211876644016322437919288627571998203395180389115172344371681699611620871507682708549390511751674797342499085652228680099289399372940388789071354112093631329615800994203789035902699442552298725276319967214523912603388878369223124683017471625887711005944742456157339539778898536666122488843457861565556225208660437769000811047448145908832750105000750248647333566093717984458532042931890788853380776472512778505158536440455910055703669331828325520722290575082413784195468949858040634592496988047969881145269701462935833546278491196302619451421623423427345116379416287739125702931293981638474148853743949021506930799403127871885302261575372110851455326387139586749364182038916406204155598103175083847510950515021563605311863314772556714378005357495518166086309840432669071429492631742674306001770846539730350893194720199789291454060819086763508430338262709137623884685569336839719013747684350375333773282722085959627781215264341096372922448042901171106721758106387777890542785430561600730679478231711572112566871563036624867594709870147987746441147751423527151832975201888556653233379458568799053931243426823407643382117442973866731691766345340339627606287036024723725028820212463843415166716)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453588510921987506745849087904076478468744564502724658427934534922488261496519500219233310886437161,69453588510921987506745849087904076478468744564478777588635524703342059218515478723316340456048140724,18418250380649432011517205115314615,69453588596499878604837986488387565812337239041946667627203870717072125401442053729253690048285614579,69453588510926961285515228332637408520458217548381479127956641020243810289366778556798109720439267828,390709971540341198560770915611759603125754249338390814181752521885666230374154661377756763089945406975090804132897565276709709772420824233428678586173147136475323802111]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5323930649078255622149032428634765453125938201038356359327290237308837292945909383458622780426561979861741923479370440062913710012440120352256704441645312285501169905871942904585462021218804022631366579548761089437396959067857529236793099464534829492345002420703780606267992630712283702800773193482441159791136510735591326230902558050767606352553040625095294774157449734628543504863201819044902872725411997125507382739953711381408971594455682550969867082650257904769448361007808082389409778667654876158265565502595850303274731453453287437131214557919420131998580481836628720239969404399927999588384163671529427888212919786085627523486800196628351219864067308711043301378898118983928011796734732658393547288578948842859706085829442988067485151652755999452240246496324199690213594231841681215765486039956128379737093185638205106735763338782979981852295847997142553068198349781693066764061015601254596640696966015792559360809878520552603104817132097832365599469038524737715369609964158952055345488139926200287365827116252588357770157526361273189032090953999214229581378309085311234148784330205580569938752209778821417583158603458009302339038035903453699087060892280969747768186338223495946808816564859064931059607101253186812239685959299717567923340296247178891095313013717012716260644932635575824912476070962853287569707543676247757473501302336147431864375490482015571708235656816229638047785665260728506803589635037841226866038005255285788722161286475245977347006248920043256304369476882365853771009912924875004524011255004551002065646320105727211071554708263677377947262055041596871374325779476525813396099992597475701526894771207589790340908285244709108129940344944464381787679489054127127668655306912335549192926996809018644673960885078989691551798859810060474340961451872984657279576390943432028385634919342710066936108477091197082234506803900221203335585288534121430585710371763088697129406933442402454053192860668809378416127355706567452896053424848296689837711636292267750823657768181829701790545277990702093584305423960283227533200529331220546201307356446872908604439650751251260745336270411940797288338452187011050035352642847767913023607138998613122335695632167607533877724007624210757272296802253321788401493739435146621131705134959252604145085121229905075528169510046903171082863719138099442353375231452837269561023226346460840901557170690828821913489861041938238266149058385908253336333292274795480514633895696775280302666865203152402362869837858109245120632438746060860843614093681830923491839851480759598886918016899453870399527652112449135883422346175031408623145066259520642452272911897705504151130916886715802272206627286463010549854101783058714253874890581011873470888867159722449251583282252632769804740398155388)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1034939117892414145272163288115025706268381246395092868635587762246953068579337525994780205725,1034939117892414145272163288115022894004195166407650297805745934540628421221948206229271716649,170161792854883598031829892273407664939,3424326298393654807164848767793603835533238124225035638316301525721910,12282960395663125387916646973763039681859555204707490913503333326899657259755770137653014782124858,12282960395663125387916646973763039681859555198714237851200276212643208709499133531626482358657861,3424150204696381728076788585482039959987221962945543703547733407277903,6752628889272553057187787548554656824644033266918855346639862664703139723189751670426701041555347173489615819,6752628889272553057187788034251535320901966725010403230260190543169312771088250548670842667274655184002851833,69453588596499878604889864964414690288809895727418669648824150274304707669414040862073562573366731774,92811777271212544430130755969932895007707173757951]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13886411947191501518495039123865079366214404902438727876084383224397866512335013334909040296944465088454391703783946431387147090374692122869017445989162110643560969519571605737018401131625067400108399293688883048835873039840984636941563533032403592734975864085123409098409942178945600837500838481504989950675515192718924251207075384394127333193553558944221624245238717138106864223100160266937700081271812493404540810791288754095232199774987962672650973784601378195030202424943240782870439113050120657149069975437739438281770752464717225439229266072825265427193098749675589011409319309985038885641773198552783500184909789070964100022738787251043963681445056783496629721529735394909290450785766762899723677484672449099128736995428483023692145551635454133693275505308845494507900490067963427748737661278567445395642996818555825734215441550155097655911633694980417913540208184564570069795908320720573914271136573885250997860635971441061494164600841628007153561635306538936669907941511334265493875087573168313233695385235569225988432336438130288719554349073471233432404771152109033984776193652646183708856972454414187236099603084355225542002722841299739177754427843806438874564713555464424724619435154228109314039589501235020795370673228152311776712643035142747520125693306823199278556633703891198572046698790808083732536325483726948894319553760283961635700007357737435757420307354042203615870325143378738536456326831718211413411730363054486295739123307986586701061883796367645134183681918711622183166571707336543937268245748771885237057945526767388923054088437277600963826510972535206118249042675927019001273016491753568672288938739998451539275880856491015569184933080548469143775040958868615787749264689338144942674540193931156587763031641796982199542636518652291475719189053705428962954027776521741053149065942743552938362831394720941022489646235827500100175519619410731380667136432045965931350922969927478573813522528838157463060441518100985494006505039428348157340751593321586347736734784466441813904778865512133393920806458232290083311133585568567446243260603126834684500237998369036991250371315882572888745794868092478889865999924133293264074151864832647087671895132396218985019279804297705560317249694880126134614047370297800832749447701241012247937349796905604288281063815819784296058634870818517383561044707871680636641938242582879298400399472982071743316406805514636118946039810735001899499745385170398472407889161873196440777842467821612103944301100442522815846119847337760240321062505041152504129197045986109495550366632884468869130853100702015874562138945190479071909657565926887446841640851722874882825648404690571415815679579508987501934017798697078050587872590835347986855918714621065792489263755673717837744619323668693518213776896470580832559118153157337561091277233675954703717)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [126335341539601336092793370131228380615746479917532227146846539801008406334607922529674469]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 230 s10 9216 (Replay.Compact.unpack 230 9216 8394266219413072040538000708845984629399796841648372322317931863594665029707374240100637350040555374715301948944862612923111337560086812953603824871953095780223976866568532135117465700426988543569026274732543993147652989765114154270037339096674434881712917176838234039484901770820634014500343068310180433846735309083810502914419085849459797842091371103406883646590696548000346963355763045970180446757045660672123532089652885312965139594899797231605862120731466985380976607991932177540243451150331671374278880632451865198410276682321723663116308938218842922657232959347942332770704966293750097166545248094042262499383180090548852610147648082782953897254538073756580683234140879660155750179431340176413021658007916267970575688477612899852105651261251426464546364844154708752605332350349431142829180174923092172563892449569003030279280237836229205870321369096929447300160470210110982209878491299885751035101161442892652086442343406114650614253324730078531152975393068261740050528370794854594232585362299700623243772886371894350279767700339702559788239257421027369860032876140307808047857706829448366140202912172831662681964648190678071594002666727494507421898101378932004408406101174510917288363527322668789152001737008842877494731182108973359840)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090600594160399574027863776670993543257036996732713697288 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9445
  rw [show get s11 9445 = 32566525313674753300090600594160399574027863776670993543257036996732713697288 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090600594160399574027863776670993543257036996732713697288)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090600594160399574027863776670993543257036996732713697288 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090600594160399574027863776670993543257036996732713697288 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=55 ∨ z.val=73 ∨ z.val=97 ∨ z.val=99 ∨ z.val=104 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b27,b36,b48,b49,b52,b61,b63,b65,b76,b77,b84,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = false := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b27 b36 b48 b49 b52 b61 b63 b65 b76 b77 b84 b86 b91 b113 b125 b127
