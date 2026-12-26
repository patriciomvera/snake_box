import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108)) (.fork (leaf 4309261) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 64327134912533) (leaf 4227349))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 18143619768341)) (.fork (leaf 48929945346069) (leaf 18143619768329))) (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4325685) (.fork (leaf 34638441930775) (leaf 34638307680279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 52232104534087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 117105840857173) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 4325717) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846786653651262990050518417430)) (.fork (leaf 53332287348821) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 70926889394269) (.fork (leaf 4391261) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801751244899))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 891386950410734484999266664488)) (.fork (leaf 4260201) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 59930564993069) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4358511) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4309361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627817787491) (leaf 65428660183123))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4358517) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4260215) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 137997098901619) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618331) (leaf 137996964618299))) (.fork (.fork (leaf 137996964552795) (leaf 137996964552763)) (.fork (leaf 935920755438411884356153589818) (leaf 4358523)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607261)) (.fork (leaf 68727732084829) (leaf 70926889558109))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 88520417992841) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 114908697010193)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4522389)))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 141302345244833) (leaf 4522401)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 128104447402121)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4506027) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4571565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 105015105904687) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 131403384938543) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267)))) (.fork (.fork (.fork (leaf 4571571) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 105015911276699) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (leaf 4489663))) (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 127008023109831))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4587975)) (.fork (leaf 119311039013001) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4506063))) (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 120410953392339)) (.fork (leaf 133605361361107) (leaf 121510330671189))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (.fork (leaf 4538837) (leaf 135804653068499)) (.fork (leaf 122609976631383) (.fork (leaf 135804653068375) (leaf 1163730740281207899548793618518)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 141303956119769) (.fork (leaf 121510733439131) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 123709890928845)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 123710025212065))) (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)))) (.fork (.fork (.fork (leaf 4555239) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 131407546245347)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4456943) (leaf 132507192107217)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951))) (.fork (.fork (leaf 4588023) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 98418035154991)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517546799151) (leaf 117110135758901)) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 14227767331) (leaf 15033172003)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 131953475846196))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))))) (.fork (.fork (.fork (leaf 17047249022) (leaf 139651667968076)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (.fork (leaf 139654083887216) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (leaf 2728075))) (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3481611)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3481635)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3792931) (leaf 3793059)) (.fork (leaf 3940515) (leaf 4071587)))) (.fork (.fork (.fork (leaf 4137123) (leaf 4169763)) (.fork (leaf 4169891) (leaf 23690854446))) (.fork (.fork (leaf 24764596270) (leaf 34159837230)) (.fork (leaf 22348726324) (.fork (leaf 23690903604) (leaf 28522741812)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 38 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18859163712)) (.fork (leaf 20738211904) (leaf 22348824640))) (.fork (.fork (leaf 24764743744) (leaf 28522840128)) (.fork (leaf 29328146496) (.fork (leaf 31475630144) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33891549248) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2695235) (leaf 2728131)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3793091) (leaf 3940547)) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (.fork (leaf 4169923) (leaf 23691116622)) (.fork (leaf 18859327572) (leaf 22483206228))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 28523003988) (.fork (leaf 28791439444) (leaf 29328310356)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 21 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 18859343958) (leaf 28523020374))) (.fork (.fork (leaf 29328326742) (leaf 34160164950)) (.fork (leaf 18859425888) (.fork (leaf 20738474080) (leaf 29328408672))))) (.fork (.fork (.fork (leaf 33891811424) (leaf 18859556976)) (.fork (leaf 28523233392) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 18322784380) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 47 0 11 0 (by decide)),⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24765235324) (leaf 28523331708)) (.fork (leaf 28791767164) (leaf 29328638076))) (.fork (.fork (leaf 32281428092) (leaf 33892040828)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19128107134))))) (.fork (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 20872937598) (leaf 21544026238))) (.fork (.fork (leaf 22080897150) (leaf 22349332606)) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(endpointC h 62 0 7 0 (by decide)),⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩,⟨(endpointC h 62 0 26 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩,⟨(endpointC h 62 0 38 0 (by decide)),⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691509886) (leaf 23959945342)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28523348094)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 49 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 19 1 (by decide))⟩,⟨(endpointC h 62 0 21 1 (by decide)),⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108)) (.fork (leaf 4309261) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 64327134912533) (leaf 4227349))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 18143619768341)) (.fork (leaf 48929945346069) (leaf 18143619768329))) (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4325685) (.fork (leaf 34638441930775) (leaf 34638307680279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4399639) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 117105840857173) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 4325717) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846786653651262990050518417430)) (.fork (leaf 53332287348821) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 70926889394269) (.fork (leaf 4391261) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801751244899))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 891386950410734484999266664488)) (.fork (leaf 4260201) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 59930564993069) (.fork (leaf 68727060930605) (leaf 62129722466349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4358511) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627817787491) (leaf 65428660183123))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4358517) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4260215) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 137997098901619) (leaf 137997098901611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618331) (leaf 137996964618299))) (.fork (.fork (leaf 137996964552795) (leaf 137996964552763)) (.fork (leaf 935920755438411884356153589818) (leaf 4358523)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607261)) (.fork (leaf 68727732084829) (leaf 70926889558109))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525345)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 88520417992841) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 114908697010193)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4522389)))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 141302345244833) (leaf 4522401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4506027) (leaf 103915460059181))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 105015105904687) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 131403384938543) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267)))) (.fork (.fork (.fork (leaf 4571571) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 105015911276699) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (leaf 4489663))) (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 127008023109831))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4587975)) (.fork (leaf 119311039013001) (.fork (leaf 120410416455883) (leaf 129206509478091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4506063))) (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 120410953392339)) (.fork (leaf 133605361361107) (leaf 121510330671189))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (.fork (leaf 4538837) (leaf 135804653068499)) (.fork (leaf 122609976631383) (.fork (leaf 135804653068375) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 141303956119769) (.fork (leaf 121510733439131) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 123710025212065))) (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)))) (.fork (.fork (.fork (leaf 4555239) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 131407546245347)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192058063) (leaf 132507192058031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4456943) (leaf 132507192107217)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951))) (.fork (.fork (leaf 4588023) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 98418035154991)))))) (.fork (.fork (.fork (.fork (leaf 99517546799151) (leaf 117110135758901)) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 14227767331) (leaf 15033172003)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 131953475846196))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))))) (.fork (.fork (.fork (leaf 17047249022) (leaf 139651667968076)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (.fork (leaf 139654083887216) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (leaf 2728075))) (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3481611)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3481635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3792931) (leaf 3793059)) (.fork (leaf 3940515) (leaf 4071587)))) (.fork (.fork (.fork (leaf 4137123) (leaf 4169763)) (.fork (leaf 4169891) (leaf 23690854446))) (.fork (.fork (leaf 24764596270) (leaf 34159837230)) (.fork (leaf 22348726324) (.fork (leaf 23690903604) (leaf 28522741812)))))) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18859163712)) (.fork (leaf 20738211904) (leaf 22348824640))) (.fork (.fork (leaf 24764743744) (leaf 28522840128)) (.fork (leaf 29328146496) (.fork (leaf 31475630144) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33891549248) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2695235) (leaf 2728131)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3793091) (leaf 3940547)) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (.fork (leaf 4169923) (leaf 23691116622)) (.fork (leaf 18859327572) (leaf 22483206228))) (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 28523003988) (.fork (leaf 28791439444) (leaf 29328310356)))))) (.fork (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 18859343958) (leaf 28523020374))) (.fork (.fork (leaf 29328326742) (leaf 34160164950)) (.fork (leaf 18859425888) (.fork (leaf 20738474080) (leaf 29328408672))))) (.fork (.fork (.fork (leaf 33891811424) (leaf 18859556976)) (.fork (leaf 28523233392) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 18322784380) (leaf 18859655292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24765235324) (leaf 28523331708)) (.fork (leaf 28791767164) (leaf 29328638076))) (.fork (.fork (leaf 32281428092) (leaf 33892040828)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19128107134))))) (.fork (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 20872937598) (leaf 21544026238))) (.fork (.fork (leaf 22080897150) (leaf 22349332606)) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246)))))) (.fork (.fork (.fork (.fork (leaf 23691509886) (leaf 23959945342)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28523348094)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559108,186104251986542214890497126556064026629,36348583872420101510567642270797833,186104251986542214890497141950568992783,186104251986539797038821883895200616464,204715715923834479875035254791665913877,26611551468874179003327384360587286,34887626399937359663845084713390104,22717804197570936019325552790081562,2795589178279578608743152335584827031729545696354209435678,43567507215594198805125342282715168,38944762041267400733681391961640995,42512821916204311943080085215842340,3763488851832612090560235606060,180786690887057399296261375476134842414,32886730854116157514563312765433374896712696565811,4496476306026850073976747790388,29856974738307891843248747082846264,25151990491887668129870123727786042,38944762046103104174287087970193471,22717804196366732980586534314741827,22068687851214777970012097658523719,40891873363221060489675871935041609,289791500574969112473477099017311227980,204715716399240931661029344854877540430,13738239170499473369203402596375472641592135759,43567269502090665129625028923592786,4753999269073820604872522731603,180786691055414826934773596026428461142,180786691055414826935007800800579948632,22717804196366732980586532435136602,180786691055417244786286724495748370524,3169205089899514502266808701021,281811994949073091083036218040371122270,34400878286054996355003299541553249,3644650234838908657026756776037,2439314167801031911181859215795346656301160,281815159004971260743622292214492958827,3644650234838908665822849798255,24989711405599679413259709092335731,147387617396,42269670743487100654289191162679416,146314006652,136650199166,3347527697054309484932488564863,146311647362,146312695939,142013272197,3644632100508856551023087980680,3288099320137791868688260272266,3288099321908733349556975440011,1677031148742581720629928332301936687190159,2991094064391856910206391095441,3268289863133344097525284802706,26854801702185222375792807223038100,28337441763843861024918,310731423911032702999990423,3169281252668872079474821173405,25962752021863400093065534578921634,25962752094399687139706233443356835,3624840776063483376198047174823,186099059659935641976475227023529480363,3169205088866370713557492830381,265862476172014914599720371987679809710,26936109646286007343011323707789487,186104252075671479867369263687937560752,43162096766047774152942870219264177,24989711368122979023220606944546995,186104251986539797038821883895201075380,43242750948432238402841872903016630,180786690857339584946068513693184037047,40242836255903469238386607994998969,289791500574969112473387018223030505658,204715715329584574506237204186199101634,29856945013239396743135804331036867,285803329829594543882776625237187825862,51026217428439573146002515154119573955907957744179712616239305,265862395022569459364472591800288678090,760349891013496714025773096096321950924712764856275150,4912455596463784758257670164688,2911758289621937579575088451793,148459851986,29856945013238511299404873109770453,36348465030176330186136438178844887,760341120219373510069379499691123885335545539798700249,25962603507745050016945417319125211,337644439194159096572332202881644892380,140939268317,41657524977320113908159717963498964063937754140897,3961659608259324773984574607588,35374632025900666463176820036079846,32778889669976225331238991000703207,4575714140242945341170752360680,4912455596463820795857493037289,370210605675735188022168430346980233452,44542568424457712653901311507501294,32941148910537959254101271706013941,3424329589804749168920475707445030308054542324329608958339328795054328,204715715923870748239973569215937515770,4555904682500627811459051950331,364893693692595524530553202105858855166,92814275324935894278573482738268549312776205439235,26611551472501694331934218119287044,4476666848432088471460024291590,29856974723799453788243500499112199,244591987771101040273507575079801098504,2674044785497858175912212893963,24502874109260193320881697697501453,24502874146735860711267074377715982,760345504724263732682749371539756632200796480254185746,3486193907448872446047302979859,1101580559825538042718301262144090851154053824177017115,92814275324939218159938564590234435809470754787613,383589347423446207465509247090290748215618569991364627249096826631995402752288,265862475865002157194043504385235357986,180786690877146625427060612515202601251,180786690887057403723516010550748516648,362235237938739197499084771006273753388,32453915510862602248077773164024111,34401264537855543892709526683783474,42837340469862738669863241236418873,364229079932416571308440481596694270271,366887535923986403054248095717254959424,45110475893359959425771834543509828,45434994447018386152554990564086085,138791063878,138790015303,138792636744,41944676733798531495709248820711753,41944914447302065171209562179834186,139867361611,139865526605,139865788750,42269195287456958222492404841288015,359576781709455861038937973864737476944,359576781947169365753277156885713064273,362235237701025692784745587985298166100,44218049870799285927118155486925141,140937826647,140939399512,42593713841115384949275560861864281,142011306331,142013206876,142014452061,42918232394773811676058716882440542,42918707850803954107855503203832159,42918965306053428892623565096096096,143087669601,143085310306,143086883171,143085048164,143085179238,143086948711,143087014248,144159052137,144158789994,147384930667,147385389420,147384996205,147385913710,147387486575,147385323888,148458672497,148457951602,148461097331,148458738036,148459655541,148459983223,367552149684165356276360816226419544440,44867007691916920606535985130705273,149531693434,149533921659,149532217724,370210605913448692736507613367955820926,150607008127,150605435264,150606221697,150606549379,372869061667305019767976044467540922756,372869061905018524482315227488516510085,42269848960903835281478738002481542,42594367514562262008261894023057799,42918886068220688735045050043634056,43243404621879115461828206064210313,127616597381139409817474135336864092554,42837994143311386508185462827782539,168824612936231784131209582632728138124,8762595218031459531729811590746509,168830454270226657116809349881002070414,44217594224227918884573400583508367,45191149885203199064922868645237136,44461379309302662587322272380752273,19148456740462739700920832449974674,19148456740462739700920826275926419,44217990394058842542234905365320084,44867027501375695995801217406472597,45516064608692549449367529447625110,156866104848038585181989455003231326615,168831103921424778598484417481879261592,167501875925639862725580610421598851481,45435014256477161523720047385776538,45110515512277215038283743703011739,25963197756440607443559670334099868,40242836246231619887554211526119837,2363089587490082194938755411020796789330334,26936753373896771997326899487871391,37159692081219635016118158491750816,36672854840490146402280107889758625,3644646608061341711345616720290,32291636424574613711617968346075555,3169281252668908119266956415396,3169281252668872081673844429221,4437086614293784211702045217190,4437010451524426632295009489319,4437086614293820249297304687016,3486193907448908483642562449833,3763492480381300689683561189802,3486156430305742534773857849771,3486193907448908483642564022700,3486193907448908474844321943981,3644650234838872628229737812398,3486193907448908483640414966191,4417277155518394959670354579888,2674044787859293618926168248753,216680227991626147812073671582868935090,4753999269073784576075503767987,4912455596463784758257938600372,3307908780684068547398021353909,3307889435804919377075756274102,3307908780684086572792720855479,3466384448673483194015612342712,3704068939906147500674024935865,2733473164185317259833700913594,4991683760158784831759117455803,4991683760158820860556136419772,4952064842608042356492755145149,3248480404358026903089242706366,3248480404358026903088705835455,3347527697054273456135469601216,41216362200272439403626001102967233,5031297842006212819711761977794,4991675297235325671585865273795,4991683760158820886948710453700,4991683760158820886944415486405,4991683760158820886948711502278,3565412400770423373424913289671,3288099321908733349558586053064,3288099321908679299764377227721,4555885338949590164649665761738,4555904681762703998716461060555,4555904683533645479585176228300,215350837716757361802056450171237142989,3684259481425906158219733635534,4753999269073820613670764810703,4753999269073820613670763237840,4575714142308998702820921643473,4575714142308998702819847901650,4575714142308980677426222141907,4753999269073820613668615754196,4912455596463820795851050586581,4912437462133768681051288768982,4892646137688395506226247963095,4120135278462438794664872776152,280485769175771770241790212776003834329,4971874301383395579727426818522,4120135273887592216790255014363,3446574990340905884941785371100,4892646137836059539611008307677,4595504256057592763350442840542,4437086614293820240499064181215,4437086614293820249297305211360,4437086614293820249295157203425,3169281252668908119269104423394,3644650234838908665829293298147,3644650234838908665829292249572,3307908780684086572791647113701,3307908780684086572792722690534,4555904683533591429792578015719,4555904683533645479586786841064,4555904683533645479586788676073,3248480404358026903089244672490,3248461060364195340917863092715,3248480403177309174984658391532,3248480404357900795702069694957,41216362206317068411627154429088238,40242687689799242252902669551702511,281816538773338265745710202053815702000,37321971167507623768632019378082289,220668399459958907385740074008964403698,41216391921713714539212265485668851,26936277996459205673996728802873844,220665883688486002845391156707193164277,26936278003712760627722096963097078,28558900489821458225922484426281463,40891843652658051479112226904379896,40891873368057206489992163032306169,28559851261624356414445016544875002,40891873368057206489992155247579643,28558900523671823896985485186175484,760336735714396183146176058533612754111600567121285629,16414829489969283978913743081716961672618578430,181245115454917082018488752111769658049384592708095]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9179665954183926368234869076660331028706226315830564451804011807849417253578167765475519305156753182203353578025026509531388344674473707444824328797337968597555464978902725625870940691629843859253102733318731168740442156827209284579911898560807020272384791678462912602774464308215206095683639085675906905285516015715561191019507369197169134730715423590426506968859830408829834682274725920442043538927663142835843264890006826018990877581515298870374729523401071476902060087222713214147046510307403870582916524796497030650887088100808530589093049063043519006847480500191249010634921691084230083236180718132265650295592075522902823601910474646773006795154656359492833526224216509037196862938775301683664245084179473182015838419784375594844375610469337313907293539084985411464382118708525505470134475234065024642362392453863484038840517315245304044471616221624911699962709054427690424857732478433696682032055397470994197873659742955812898054820655311286457306646434245039764226200259713255060077109938459076999293781714802736912237261318963437764336627560592633310206178137192770580773990672718027206732229391523611321948202493385834325511193060647500567004230047242978021317612606815027696928516220972985077558245036710223912257757928427683594660300631698842772830384562557516019504255134894951659619829950577582406919689768282319392796362803565979715536439053836206206085059550005272419792704034960655709405843780157495339728519522742045534334714880230156451919232041031181768343451116381617948726998248347044468955425593406417981321874804106407586660406212108683540850259082996318273209648546342048126186281266156569001730626691887111163698202758183086349557139752897578518470544071860838373543084893806142060503189469413770240160333812754322168808589766544986041337040191704521425670029317068681146853506732504479206754746781420790701955539499743035377441295491302254926554538992675093730912903377975517203547677454742537179281724563607503966962009028917986982405738239572604052775402698937751649849338360560610774158789895994511017315880317014869257173773105799852105207118956256490799524120398359925417130757453070215231996439051466753941595074132446811598674934995951657660018130389555911367701310785119714134138052429946282962362866981223512065275575203816217763562862953102318589167112748374080358901276466557143758086410871206192150301851082854487919397296335944681234614399758641995899041882958320532601019986736427146507138009654309359356940692359003486829972620646275116107508949892679219197615763712852491066965360932781979056608839926534676886478889992582647743721692242605179542784064574887546928440201232654214565285122852491671325963671593170939037581849681295136219504419092019008227367537380878326693957723255474285261801121724339498690376482294179470049788037676170774596996981334859262850486225594257340026360916673528412165864370017488147147151317134847742431712001077644354275814684400208700254670425463789240232412047902553001340104210923505201349137875897846092896717740865008893758168802983738241980903551973532736556781105319683277714474137166354155590595996643677081597338588883805529190940130585193833457351813461228521140322157628573469645260705895177331647246033287976638920857323089630059634175425449651391240606405190700339420992340501364577220330306521228271596244767409140750918210347599034220120391626090024276847401302222251613285569661951085727010174502757899839864959597297133903382692939834614996109458583856580338813328572179155016121086659842749360682012749134985116208592163132737047149913969199195758724442313751985958917341274015078753501975984255761006162050343092394627380003036740484047083696696598936496671719107008702138411862571903084379842158974291502226352283754027001928499341625251605841636701220764281166941790867477303867578973641778607730261047397872399358420708831374310783367814397084465677911330139714221794361132766771784200751490602137792343198317294851858254522441219591898605417684254463394639305245646958905969128136040122596672931480820673512897683672365091028000678339961054964609513438971321679735733497894121507025687025251491025554923976759943422375431625473819031774830963124677347052927977080752623364135238040644163965181751272681181953542317007844362675783433461803861515693433866166785917505951662231505760920326215463623463711918066760085796182463020139478)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26611551472501989533895802172477954,26611551472501989515868194491077123,220660853759855111717377115745044271621,6228714456837420162823453466261041760933744854430121923083,2983764622806425916698300376969265524183565,265862395022569459069324686621476655631,37321812696675042520708286523019794,51026438107797457833998108786881445888919152082764960601412117,37321812696675042628810070742700567,372203474579307724337596985681841820185,3479275619725248328983523385117586881175982619,38944762012251852933385782236811805,18912333322331181515754800965945748105815396895,38944762012252443301271329315492385,38944762012252443301271329313919522,24442999813296436505318398341138542799347356197,1017796326450756385323303527610906519970856638473638440,40242836246231324721562065900442155,25962752094399687247816819930993196,3961659608259324773984574411309,3644650234838800511252675727923,26773880095735248403402004212552244,92815613369661100180999679143036698266698789098037,372204367015233805325378681560091398711,311059148824479106846165886140378911292,26936109645077081523396694264648253,26936109651121710621469840138179134,26611383109028836191610010159288897,3054543353178632075597302829902662729667139,204715715834672574343773432228915319364,41216362206317068501699146976498245,204715715923870747649659740058528387655,174443973988401363246565036099699655027577094983116954663274222152,40891873368057206489992157663498825,3288099320875715681430851162698,28558900489821163132080306577183307,41216391921715633288841700593537613,37322139533397595678552304642298448,34238985495089327422093531833012817,3010987210212751952273990880151396398600789,285803329859305104825625751834766807638,28558900523671823897003079251268183,28558900523671823842948886727496280,3005542694857550762757587873009091034944090,3308045391662886267324285260379,101248867491562818833801255342198914292288746921722165474497117,32453905642403350847595833979310689,265862476172013705378482625205320028770,751327671079381300143742187551609514912241527158018659,5715926698199603072784978719195170321350348924670300194933739407807078,281815159173344405303593612030386639463,5031294214637899650934769095274,40891873368057206490011954241606251,4575714142308980684023291908718,11329965592705742302116361449866802615818326640,4991683760158820825363172201073,2373973971095984761285114265297955621311090,40891873363221060201412510434497139,16414829489969283978913743081716961676645405302,3248617029061636549418909176440,297767842154857183824535649307485180538,41216391921713714629284258033078907,41216391921714895220887385137386109,329669314608361220295993045049566204543,34401432955729326045929113350574721,28558593474646200765710439315116677,8632008733586200182221908076269739626214034242293094158989,3248480404210543035688134414990,36348613611995263976402144514282128,22068687851214777970012093631697553,3248480403915305045320213467795,40242836246230734317731287641002645,25962128096456232452716146101064342,341258444614200919313745958197302217302307576102359704,19358429900718753340938284327875011848093274777,40891873363221060687834253123818138,40891843652659379770786331343196827,40242836260739172444787531461333662,26611393006504373730557868005102239,204715715527663444600999124053932511904,38944762012252443247225932884710049,3248480404358008888690196353699,5476929649892202222477537252004,19148842992262549350840910433325735,28558870798603771284565122683507368,29939332398731998819752833281168043,311059148814575586827084950650304991923,26611551472501694385977413647635125,28558870779259482215012583921947321,52093929536524157817533,138253991962742876746046859520825103039,760346967697946270602603762683033794519740114804871872,26449272401930184010181749831209665,2505891692298831159309896880835,289791500574969112473386972039515607750,446104400660633770826764999,29938074632308680851132003371258571,11329965592705417753852142080290892862218769100,180791640716103037802978328794078909134,269408099157023010857464874322448136472502234062623441,337644682622696886934710375181049500370,36347989618887069809970807240135380,29856826164950110480566163481203414,40891873363220765341772897511543511,40891873368057206489989958640243418,7401203105091127035158382414865147307654759878923066517983881218757342,289786957275600186021736869247859725024,36348583901434321181318742463746786,200727545634048443732645679314963469028,3644650234838908665820970750694,7400923369115981050262534844500032091759692650620798788935593362395884,40891873363221060201438898713957101,180786690857339584946068513695331816182,22068687852419423748623281525494521,281816538773349146078086733716388057850,877110178112268768862136290553232840596446330721768513446757896959,186112527843532957715494280982608220928,36348613544293647100473243922862850,2308629782974481707271758689410057663419139,506871652715081234902658388511239532956534276449362654537688814341,4437078158896686718790319641354,30830530399283615249872344632398603,329669314529122173022133540928552866572,3644650234838872628229469377296,2700778631159290431109806842722149849273110,25963197680277837977869680838185752,186104251956814728986137381747525161753,40242836246231619959664587495084826,269408099157033899893044085076450046244453651451056924,186112527843532957715476266583561868063,37321961263987309521768161523143457,46824871511653558779347875474421150159895596312693207802801991975567627051,24503042582760059558288850816504620,26611551472501694331934220267066157,3288119872614595078127415235378,26936099727048771907200412662764340,41216391921714895004714603023602485,186112527843532957715494258991839089464,4437086614293820233901189403449,1524633828094221989609904536887531498246972,354245183993957794326849152608494523198,180789044280397931634582743388680098624,1524633828094221988398912501788263712035651,372202663164052316589805480618274984773,40242836246230733993472114470327110,180786690887050145888953636101090939720,4555904683533627465186666746698,29856826167367962083766625080087372,1341088528850547207576482719799430839476078809672061775,40891873368057206742191543141798737,29856826167367962137818615895331667,40891873363221060705848651901342548,289791500574969112473224703885473125206,51026487198542791141874726225649425525028707017680995911308119,281816538684202956582497904731738084184,87584989752488668911518721575666569273920273285198591325115227,281811994919364948582176132473665360733,1655307724624615055141867716770285349680146847406953314,265862476172014913714006429475520648036,212686865157322237048653658938628543333,1524633828094222000490236751289607484871529,180781498580257865239828013289903985514,180786691055417244786286724494137725803,5001584855536527631577253876591,41468604950067456086899,25962128092829455029901055595910005,28558900489821015504066916299674487,34401432955729326045929121403638650,26611551472500956462171267321205627,87584989752488668911518721575666569273920715682790590113911677,4328145468409266096091802047360,521084514452082658616742788,162184233775764140360870569237741704072,25962752021862366931282220647486346,4437082995780556760637812773772,1524633828094221989609609208833969004155790,186112527843532957568442796535563948943,337644682622688420911333418336500749200,28558900489820572638091759902823313,2308629782568754283408842757536114598482834,204715715834672573900997489475398570899,29857420400348812579478538015904660,37971087502988172222401559665480597,28315135193648142646317009315632022,22068687851210498055109441380160408,12489800319747866528963891214649456333519623066,181246186805370930926867942350519935138283427992478,311059554472671179879322269063951553439,37484250250168539914656309943145377,329669314529122173021809283954405446564,269412849394183482057630422354510742272736904391791526,36348613544294975410161736666747816,3486190280671449630956797825962,26286993318060046896767398479762347,92814542933886252825460944645216400648388741108652,180786690877146625427060645504041391021,40891873363218994328232227413595062,4991683760158820860555331113913,38944762012252295673268945161786298,29856974723800044570442618959860667,4912455596463658604682418623420,957909102869360940312429130533429382574964507863978943,5387822154583283352093532558272,40242836246231324739686415571915714,2896650335486922270927977336381814061732803,6228801276978639269256289912061954648081322982612028822469,3644646608061341673967591003078,281815889647099267244372945263656178631,1676348235444394245954088388606550823215453091420083145,4912447133983083493446827643851,51026217428439573146002499201679733773992767201514925554865100,265862475835275876673440246468148990926,4912451970867007552095396336592,923208409788094064445799510613870426216897841039440450599480988629,4753995645838190659735691203542,2308641080357651632479820136886931633214423,4753999269073820598275452965849,3486193907448872446047034545115,351586728002387962581041538487933834205,25962128094038233131441306458690528,3248491284690277327364642051042,180786691055414826935007816193742738403,218001829662727834746766376423557010404,3005542694289365978359956351844898689717225,186104251986504738041974677508349727722,186104251956814728838563429157848749035,1524633828094221985981060862559005362623468,13536521233394418216491072895223402778407764811940005614574,42269383501496202284133504157651955,305743048296170241419773709269246284788,2504647053021479994405300922963166128116725,265862476172035466043487901105787507704,4536115777825355249546074100729,54455112777958980424698,4209303229360236072571131335675,27422946905149826026989546490663932,37159692092101738334143883918808061,19148456740462739592814643741037566,1426203646406363384273394832383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1593973884385473198437804834187859053516199465325362973903574305540240507494812221737874515636439604849362327390585143207162420366996558927028478841299175049385943530904997387908184588024888321542934887197670728078266535468949120698604087224298002028259812572642135120736665266424502392848863365262546169987001891399031460857574545416646440069702262993165013941534750906641401225686971585835278617670393914427029763237481845077016556831096242637150925745194313492701883178318674024052398081542704799026088741605380418357103175966887878919965117093164368740893905821409120025963240353112632148831410171356352545032188730165339806677934507778150090544423722194706287526651505374129254403217789594815496200566595573893420442412790202712729813541871011383875075648123260370852978266455902515452555094227229701069572717872637569238262450529236047272315487719277618490758823890289301664656957869323454249594112593578452893182027324716746979864021862629077358343136969629283438434201075217333357808946090426700206883973939411066658681162413948886366480107982605064499614174473303662669454656947396012317545725237689387930445642296689191723431776004950561718843269234193548844664844514726308987049223477655440433371560182722027737147819848590382754405899331758746579776254566989335616391188581178784397376386908841583054538304411600707666950756342880698881643782632416532356409360240573215698933988245871419362671150249417149006802161444449820742420902215387595110128894330467212241976503281932174401459291725412359442588868104129434657018994371026384154009817377618556426905440593908334085461225604661383688060592545781215782135825456664882122489675535244304176530832641268601596371203657257883824423052217423907980612349910139910345200940232424324657852077869702382013441503833100866977700097464166974949422346508994339243886158634729908733324579852379940311184289654001345307239475071663357694731385283581659787553688783490106188622588560041859482362064190730797302671085361207429060461258809625238979908119861412286765552266200420536601268125842640880051426551877235065835559499808264731659052816587793968254774524944832618599127129172234819024889509095676461261830604787133357449297636432037018124304223134399902822400040013326893878478896964616874145368516231125395583807434346870026450535156477962293429238901374485751568433451318165716254025391894729095085235779741181621052438053757990493727907852236017561482841734142928839024880536330337133851984500113954914447823498196759471811518208985595026137527893328997128389236668327400806074465800499138337009664691475564823887061285542595033063075193679509554051514490593080590980625632133240806416562472323715731976643885312994943392923773628806719844772684089715382874820655170635588084940306942779805920245189134736319671334396631148407958792196185703614206412308972306533061425922936564625142814840947598905154734751627930457434294519828401205052956387045553800737079174896924888878445782872105063195067035792573082371000276862520930208919953051494723695000276515894287334396319270041696544496948691922929107318128036170261733857398381072552445100191852166390117345039130124902155195390056704061071989322901195238154189912022094982776048475455653966157078541828436417084014083592201905422879662535090552652422803774424616197953567806256241751930907281897222683211134501216565646182392370159307147839422999562474304635518581464860892633119610115684818783517656709137441491152368455986017774562432364918001381114766470437534916162273891668597705087082129103565396047378140285646922199642091879107670924333008700182010254853145667415120517587191022122910460041033583930255727219920009341095407548117065187962264796864328478576283296646337076015526678851800523172458909512466926892312100611146544632049618799761158324818287144430109731277671058027171693438652080454438965229123424450811378937935267883563282051923301669688891898665386132949158235096706)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [21905774882800077508576728058008576,23853123972656866553195402505589761,36835133924360283479665662222242818,26936753379942138965160789619938311,4437010451524300507314308256778,4437086614293658086721343984651,3644632100508784434046025896972,5159836853209985630387390551053,186112527843532957715494280982608614414,186112527843532957715494280982071350287,186112527843532952992695430557966013456,186112527843532957715440237787079775249,186112527843532957568442796535563162642,3486190283032686928783437370387,32453915507237153225034192329905173,5199430377267353556949168985110,5506654725619777226352996062232,5546266388730122256313482351641,5229169955971864506967905408026,5397655544949697129464526443547,5516497788721093635854842369052,4991680133381109799695511458848,4991680133381109777699910095905,3486190280671323510374143104034,92815791955315706860669404624393701683093110199331,25962752094399687139728229582410789,1524633828094222000489941603380030085534758,20608176141121031749943739532055591,15577564092362419610404890259657768,20608176112099727232273299628495913,92815613549338165932336335350618446767886352454698,180786690887050145741343654714395563051,1524633828094221985981060880573403872105516,265862476172011286936547585587996529709,22068687872975737888951016173573166,163707095806951563424863613256323665909027014186031,1655307725828887979585258032611585816441662645957760048,204621648525601571337586618223614160771671452455985,1652315302430981793917121879517798382528120207743849522,41657524977319448158416254658033963592196535981108,32887310717063413337113088666322112093838343509046,116932263533857536659232071598319016421005533418551,112692759038186976157081186305158818958779754252025966721766456,5715926698199603072784978719195170321593817071703854685060356520547386,528338069369770433664980027,513830959534394883568505916,27422946905149825990960749471700029,26773830569670458164952863059579966,8762981469831269181649889574097983,44867007741484650152229848714679360,42918331422724727862468025071539265,6228813244119153518729555886327604694131897564620474225732,7401203105091127035170439803373127256729702591886843460759689123599429,4753999269073820613670762746953,26611363294734209913816903898600525,37159692092102476203906832300872782,28558593473437274946095822220039248,26773880087272767395863820668867665,36348613582981044467807019990553682,26936159162678652884555691091956820,25962445012733657300747364502115413,25962128096456084878763556424651862,26611551472500956498200064340235351,307104498373771494882153562,12489800319747866538845650568653212261789373531,281815159450642974103518793608595772509,43242770778445114142980012639425630,307102727558389216710104159,180786690887057399443330880924664697954,2765985240126282349265616979947581249819748,307098004867506436405859429,244591987919657472651088220817162933350,307092691088311704374088807,40242806545342526425350395924059240,307098594983146421737624681,2613538739745662274538548713157635013481579,307100366086913007689274477,307100366303112178082124910,307104498445846681106125935,307100366303098983942591600,307100366303090187849569393,307100366086776668247430258,307102727774482833986688115,307104498661913910103643252,307102727270018103070037109,307099480607159876518810744,307102137190508069826991225,4595504256057592754539315238011,307092691016236518150116476,307102137334557287205180543,307102137442643678262072448,36672854840489556052283616873845889,307100956454758970200298626,329669152269852600904850143745189221507,1807748759076165208798209970723389540045958,337644520363417635294140503757097931913,3005542694857550739783865175578043629311114,2177975977045039327527820152583231652762763,8632008733588430256761035918127953055049999841281783895180,2700651025677343301486909396623889470461069,20874880575547414970385821187431878200146662542,12132988410529487845262913324741374078703899791,168832483729413117821479459268248835216,372204448045827342873087135775726113937,2700651025677343301484253065477275295028372,307072276311779123620624001679806043285,17841979203953043300746317296931891835472057494,319035328382805062181045809542007755928,877104953062514368526490989417488232069459086905283813676106749081,40242766921589124758391021220959386,33752148233809870582060901936764060,42918341380648032265797240302507165,12533438077971378875272421178090791512704128160,3054543355694136167962090991794786087670946,281815159004974887521045105129060308132,180786691213895330036846605238414873766,3288119873500074831258585699496,26936278024267008336379222115620009,1481023850745019858370272204675566182569130,2700651025677343301479678218842227146626220,29856974723800044570458016686970029,36348465030176330060011458282919087,3941850151993125098955074540722,40242806535669791468611287131788467,32454083870705731396463146419360950,9171381261204932511828412091348095080017296630266249024696,12489800319747866528963891362259437720214705338,40891873363220765539926882532463804,265863855375867962913309200400767259837,337644520363417637064811762051101103295,36348613582981044431769426878960832,366315296692171233885787332,1922051727291380289608230757603231918036180,26611551472500808888218682208195798,1524633828094221989607838339421689442702552,6228819238102832830536411898198665575206750208203872376025,168832159131683289399072390761458635996,1487691026269656169916755265050078335195152308705170657,156867321842132405853503949265734341859,3644646608061215570974169535717,168829806045311986642802978378218902758,20609265639590651898085404767032551,20609265654097761733460954863506665,20609265654098647285262883978876138,20609265645636166547960479755932907,168829806045304732054867622475435775213,168832483491746767561028375376466154734,168831023108737704692656118664849134831,20609265654098499603223903245571312,168832483372903314863812265352091800817,2613538739745424582797893724418202455643382,38944762012252443229207136328717582,168831104238376111624879770450149119248,319035490691580148676971155506516595995,2618981927982515589787164376848038971708718,1383053771122908542917751762244712368837936,200602429819953483517206547210033536046878400320818,5546274849882225553863759467827,2357306247030429951114795390328,11330085386055305353202984925398415688780518780,1383044461334175625371546942598582872085901,8478221264718864407831026942084306886229048495075147324581782626457797730305442023948291749811600,12132547385307178685761299984929150615064679826,11330134395358720495483777047680454612740347284,2613538739745701888620248693388344474080661,40891873363218994328232229829514646,168830779363257038324257597572582217111,1383058424394796122671637311369066266924449,1393965405687933247717782063706294398096803,170161792686515289028049539732460672421,127330170241424504744332807708230267616967998373618673923035514492577264834431071366157754,281815159430835933474880638420690146754,2765985240126282349266649871514919418336707,1643335836148109815933864119924546194356001411655865800,1776422701533742827679202799807137611394445704132593601875244281209647043534369900875286320596,568963797248530267938358043977272199809961017600936547012701470248255977332449732056584383294924532225515,25742245351710838875812697229833857460568157531348837689931042331335609220905420723694,7780120749545908632875311703344405683691764235641776796887315714897974626664334281903554524170353209223943675,1524633833124517108780805090994898862347772,168829318990122473579828613337288283646,11330003725600189082355988334139855390506227199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5504551884857303731461735033794641001721732289024343058367564117069032445343101162470657599844747998190852648078350382036031594707774109727387288916467321286099253944480004356062662252438338784844654972441647744823867989477291415949766641293773118308924064654787540475578712877566917140435028163787210187746830822210156810342346406294921279442690890068256911278940905339098384568377766447934343033322439731604108147972407364722992087841828616473411568447841074378746200414037916301947250999240255117104971602810127904478425570602576699751737071757776872046337449847018004292223176231744114420664736475967956903524183380107991033174875711566345418058195855800378286123524383125982329081556717325713117466641600082902568262396845403505137809117560458673746606249785859737941476280260268057824518916501334862594061211653973973111578516287810384564895998837971713060996602398416301574629854308308867081865477371736846423584622800351022015822025070721778326381168004667460959095061899259845938435595632729132204239487970049740802666697750919857002722114034673406963717550546231430383324539340520454390207587857569240908264581714344529475400196073053651178710641703868429000778735156368310873023129494123086512873604763028058238771819731827037272769340686344350929438036413667722617834305897438992871391891465233358129398001761130049570142306122357124764660503043097288206217016317714839757139579357744537760637794728521433022973418781612332940038979361119995531963711216836870690342440602750789492163019491315182821350981898526267844219604997164711212968622334328874390823690806355105697054438482518983132257585140900628284013633511654694190265033951045334236063061405644761278888851050753650372745792388301310374117033283579568901605466686702802765043886551767532208218969925948347394755607796842709901187295392336703357877413193817515761163111663875205177419476982946372532779534223230545258457007756505618919163682904833693445559161781337564160637553918992809929516288937023104911208225407039589893703552174124524537467391382769545206791925616914967277304840924892091413220845070035359659321794889641622803186989229631823946811087867441236091611059103395097827685812966238889312284434308115095046282391314911367602245206618099286150955274224658692099568714137695472766099745027573380011909142152617794002881450917156757292462629543956128504067682301620531359047406520720581274518423857534600020275310178280820950371858701244701879954644584289974321657164386007164889535909948992684899970327268390520625997977268467178421769044982630189793088194635964982530759526013119980967107923238721550145510271512461446600996250486293573393709020531209360400987781913585839425109941340479545764495005362425324965931811554228994376898312330301103145973321812696999094216486119556305861271355717293795755659580042607295305801744419505158667651346507097004917900470114038893719797226820002991999450570813397841303085484844908901223040996286724282976913283935428334332724123942423290853835381897580243821505202688609719635398486344351828009563967348923988367537622575582311573954698214321436355939209118972670808631612415899837134774323456326265687758631937127471157633364088816123853253631866555649498232199020691175693752568799114975112558354167458208281263554459151538247478397225226868940050884348065984309672014835987251374332017163216203792470931391543434142753523215517452154778779640823004945107684301858826362123853264683940970184724468790942423977831549996738431168065208558939084371180204014517825470986902622329409911596720045006053486276645092771818482310455830857188054879158694040471964779372630324182493776653349810479864424018917653343933198282280462973783079172381671859604446126096270382)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [168829156730845644366465221759277995572,20609265654098498594386786967000817,2765985240126282349267387741277867800401655,2613538739745424582797893850521191045273336,93547434945367169327330513353790057201907314071292,40972983157109482426880936254576382,190364379786527528689797573576860951731489330009855,307072276311779123619326819836822525701,319035490691580149710042763475686922050,1655307726185846922026412501736418576647605433156376400,38944762012252443265240331392653196,44542449573744375997458735486310291,568963797815901808438199011139324528767508532803966461060669606880186574749462636762984354409762309379988,6154876281481756278535961121893759435772867077422176114581,18824324433768419273541641257097110,45600675622578395649946,1383057094192898005207434021762363069699998,171958590965940589901259722953522559655510367264708522688468162925587497976719557064517688928331098742044516173671087786021722086,4277166614813490901948650470765436138565176101474808668628860225317501972765127687735182001394667987045007177849297442799,77165560643622206498385326961005277416283114818075725154706713048423059008531208253047767447353700107663054905229883622472912156946189865859764001645401943714439331156334705071923731406565117108045322239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17918510622414646416481043081258004985693096914913062130150714180991881125784318543495099326888329469623627751719425503150303488447823913245230592939020508442746500164955305671714946719506790760445242976891212714172848701174926510129621281571815478182345725210365409124090637118318771442257509926954634300329473797123983334132539318238596928684190000560247957197879795972992224010867849955605593115983137380327687219470651492829866458718198413006476827905132396174534962969614129894061353154229911279692094858278536044571673392691241665846392575715983736383327105791206417577072764225191119913364325916895177459424100056330464412413825767750721035329458273668588630356634541071500574998686662791015846047784707282379114548585455231107246829634242422270767853175870615093240650490301484132846977821333681050388757272652880208373003293492973671802798244172372504917990100050342179719210105924146447938846543312848810910979337987803206523406204483468043562978485777218892394589393864912580714590011071617215797919725177249691020701084495273483453479813096894758469332229565311491773774760688537066899353674852786444431555628003393061853319999337673985675555642764676119012409753444202114297049733851234852365754856107627747864788120815490751664883560662849692318238349081590250730173659905746797868444550072362533066025608924658672618348429947918310349774994120960224835139067508556852490995401622703667914625957988711150371639528442441842393162227381645052136286087210587084710886345040835823223900881652119999407464346661965069300303362043626446896516223632427046474347538863588591977435346731008730091406058230022251712036277226871956453572953845068255314134386865597524277213687232756868992570533809915691422203844830672317155065918836707623122613984923927311520384397195032627965846161394654245886377732235736980526162075846057958562256378826006323615042682601901726732472278925197570976713289825291890173430431323353458259028654213805442508080880259932410106205059069815117531977540939294597463818780726108416671381323803391668937444140169515758155374065417795451484714068953672841936671569009830891527609629071118961699899793800529890012722802116388597091234495178343580836319308984644431980000897418441268656681655812146218656704054748415480361968223362809198139748429489580747005324460825246983343394809091675073067754527260261007829996981632911115932728618146317882757608425069050408534772008049679116504591731909810733691497013483342788563076315712568042754059481697412692966670630415825583605873909346860559385896511656274872774648490387196172283369142675361313580357021971945952332063141931213128934706365702673587029808491638138602167775399667086836840066423751630130548506790391634143711181861259784159378112132425083212961586257086210608843202404938016204992605654548239409458542544754890716605741218981593436155553221398242459497922626281878817987974871952977884497726)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [16414290442819995826457161944552381760980556057,87584989752488668911518721575666569273920568433103770677942705,4660951431707867745101499886666245092992477425449602529392128972327288836609989142340536355152124237154720181,22123733202349445452019761459143943218176334262,36348544258338844324355649970379191,4753999269073784573876480514488,38944762041267400769710189517478329,67342073884723054177792298620839888411520144746443161031554135332075809020637235781093981867201930825052824115672,2613537410111780598554251632504372954798553,2613537410111780598554104058551783278385626,67342073884723054177792289171030537494007899911622418392743788237404108106753902380322282701033404877168363805147,28052080965672271208264839682907165682267766085956875694066329763744684516,3248480404210434936088977512934,3515202151245857566274351903750182827178910579446587346983026281058643546526866072602917177410826604115571813555537259509191959606143041987540579032152531900927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 501765121178717932697597194306471230808798495661034920855624863206950481058853092089555081143142694315277212927262104595180248615533334321669780188358417124617195108383902437372398576680060402869468544765887726358760367772522312916990305905038228956273666558129756264407679650768884469557998858876627761959256706421499061155051088637631801271507667402215418770999091073916516735337529039664108394455396354492104332402056551107049398801872294654155418304126170666519378983886656434398468079772896805305667090351129783274470147872758527561366555660919563594750277274929360994130630685112028196176464051608430649906137211121377887184882942292776652747353798887412417675715090405446123082045766001846865209708610986027282964690454803619943809706670780691817192275504147398296981957200961106768163238921310171457830064704473320423290126789878922511250603416447235340712554509749114724903933143293962698637941433263469386644191835937118796192326909410789111497453485511881893121085121385718837806885519547199005226880475742873810501429198608842553404870805594470254245851543830202332037235405286924702448932126884512246879104651444990901717239116769370371385401280279741948387184111453619034559224565891231229074074461687575632625879962278661005830534792947861540621419657254119431304792872213285524093561568075802471992087935066476811830948261611672828956407471283497257508943685028406140597839041135337705317830687409521978158417430221559076706271394492736708787303511472510268609003035939854520712097880089419534320755417285270739928508439696600027746767167456777636225415535853270724997166422583303777209311440544947198535917773656860073699946576577672044630777718613566054022330607362938567698786218988814119117751068835628732464155474936937870123629714149553966224233926146261234400290887958543336762556128962898682891787561664726405216223626847936207783213923265499192062385699867586450101883218715547904557233619680545308054620858189894597326417712939995146404006191615099987647777814679593828049079222713823368848093187278655659754891290947220557993824667629947702208452966054222371697596925997129867718058907283129114293305883853658487700918419367253796462057236361579865064543223110873728901411618588437705156591856161918533323668997487015034704051905396725355909461533900311885856332301973371368947618542048334983924191218599377705578395593410303108730980107994409230261173227566089405705455428884870031249465625702943942520805008767283476746762914484341375070248415214953978189451994040133494700941779676412864196246780047821722366320136155189971959598228773413444424898875254094928288015784740876431206014884431848936000456768871431844335841916549976175108947023292855876276618468658586225682758919002153648977014391175350955883264833431231270084132862823149324240664363806534313498835895917431993396761216609)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4991680133381109779898933353000,2874765256119610431114317113984751633766962,20609394405902195605414496171596339,350926332983410195683655685715863607861,319699942380678170810409314351883622968,11330014615965239826388342536995014070739835450,168826073289571400750814541487950699068,20608195960251656454001572108048959,136924845225330047798064499586089622081,24621405751618486074931022498574361195305704002,36348613544294532688310568200706627,46824871511657175199108098031611370008338927525800277766164291151144950342,310731423910997518626855497,20608829787971539804516355685751373,1727532843394778510142270498764369669719602893887281878849878712744443525789134330017768282713,3268295909090913988742438034010,2416733410593332912086616513118,329669314657878820981351927800232548959,3248457433439234608620227500642,3288099322646693184499247094371,29856974723800044570442618154556005,119640661944659328703080224288400218729,1484768762309636777781486467820033495605395628194273899,581530805432814117352053356,2060145019929749903983484869230,22168323789084713420612625458460312759684045423,329669152349084389163555709875080534640,4421878881678366561323925612962742702193758389076683844097415449942645,348930787247542048227791371861170952822,426761587546799704031468152,204715715834671364975213941032007899769,220665883629064880959728941110247463547,66695922851342401731959847124905307769539287748480157731625596,12533438077971378964404104006638171305441073790,128627755303740464926386303138740735911641366764160,1023782637246374174374468139226923248000974142375565962,140913745681813451726148126357649234574,3054543357965766047199626479617027633781396,66690969631197032296141588486259545276733544048763995127126681,180781498580257865092398186884493482651,38944762046103104174287089580907164,200727544861498903604052904536343157411,20609434019986847785215778357648039,6228786308278691303830858555485959812455237087472497597097,107068475715638961001768919606626981453791392444477257726139052,3466384448673411112218627906236,2967431068788285424300935087003773916551869,111089989519484288151774051636416910702092663722017216187865790,23853213104339695100575195242535615,28558870798603771284565109798116033,2700649696043699324495347059436044650158786,3169243775968500065764688534213,289791906777763158809924318839562705608,3307908780684068553995091122893,204715715527662235232439632857025092302,41216391921714895130745019278203599,40891873363221060705886043618187984,36348613611995264138558119378983634,3248480403915251002112605723347,1213337482574079236050416886912039377805979827977821617514705496152794,3248459852176353591022632311516,2989209142624608967711364688695250298411747,770186931054617351979978977497028030124336076280786962577766357734,4753999269073784576075235334889,38944762012252295673273344548936428,333656836316633305818327291729809185517,11525581781200161890199673019768731717154987360776775998190,4437049137593412180396773513977,25962752060549764190503218990455550,26936753373896624423361109497649921,28558870779259629734908781782899458,26936109630568790988305223232166666,1524633828094222000490237057534387783506708,289791906470754029067150010664579898138,40891873363218994328232226607897379,1119553376611930238258924976790311678721527968246209316,5042020192229375346190118065217758370162350652055951579220590832229157,40891873363220617479585525315312424,3486156430305616409793156619051,26611551471292030678585439728966444,253323245952945832698175731069971688077245471232904339927200022491494455810861,200727545634010967032489831789606673200,1677031148742571843706129654745170036005683,281816538654496022417107622021683223348,855727453299151705431290333532192108031511412372274419098173152056,455959624349291980612438794756343141868502452902240546062067981407341806295867,329669314529122175530890734953051888444,910049194143779926333982810822494876060891937074890848823252622143,908369943887457439922404397902976414597474086267771021910194723653,252563705030939839641123597313348868935,319035490661869588767247785635882048328,2613538739745701888620100128507497334315850,184168653947468969907482902356989914389424039926611,3268310416200443119517873314645,27748782776916411182618673947646808,28558593468601128945779536491977562,204715715834672573900997509266607872861,999835197529377226767916344217205277752262917137767263,40242766921589124326005875112581985,353595011656118440685056017081438378850,7562923292984066614857951449888469832892033309968443907553639818337126,204715716399240931513455381263373736808,3367464108536527704703445375851,4991675297235325671588281195373,26936278010965872715395334322428782,311059554472669970953502654434776849263,26936109651122743585088175274859378,4991675297235325671585865571189,66696021173528543620807368599910057101389037924888812544170872,28558870798603771158446739052043129,307095643360067401065307002,1524633828094221985981060880577798697360252,29856945013238511299404872841337725,337644520323760029755662765191688756094,307100366303098983944166273,307102727774482833988262786,194748527886597060954438363504550474099199276325764,2700649696043699331752591019693786949098373,163707095806951560260609619291902027224344964635528,225985959668106341627312955155345447818,1307705524235362103491457352333503247477071118604857828405319833852816,32373003811553373743090387130620817,3169277632975053031883506981779,134472424053346829530912235396271729664673727683479,3169263123504034410500541160344,1524633828094330974272543155997806646926233,310731423910927149884644250,1400961865891750084465633453931906459156453945992715165,36348613582981044359694239849683870,11330123517623202208156931598945993977303735199,289791906470754029510015992413751483296,168830211346811929573527469523460070305,2177975978505551085985093275964985951394722,307102136325647616044309411,2765983910492469977372519177191936145365924,34238985495089327422093532638321573,25962128096456822784548699386715048,8478221264718500142592347195507036471699155887237902469384607151772618592535759777823165239106473,307103908510236331661466538,307100366302907668382489515,1595389806252153703421801825166832420255186735115377580,307099775862982121600981933,26611551472500956390102677898501039,8478221264718499905440196560909219514839478325902915910790407760146060209713024253782750170028978,8478221264718499905440196560909219514839478325902915910866633004583992294975662930037001695632308,1782773906576925186282236255157,1069691426925276478632840240054,1481077686832242582297137764856648096291767,265866208145281879158458834663489674168,265866208135380777286110816674767182777,4912451969686253841373817510842,180795615781165130381827477201077705659,2177975979479423655979078262290652374506428,3763492480380742175149576854461,180795615781165130086607554010105551806,180795615781165135399702148816849509311,180795615781165130528878979239771380672,265866208145285504607391823870806203329,265866208145285501951060677256630770626,265866208145285504607427861463918189507,180795615781165130528878979240308382660,1481077684479304749297151660751038913452997,1481077684479304769848595464308952161065926,2177975977126485881012253902192330083408839,2177975977126485878593811967150514005089224,180795615781165130381305026650094967753,180795615781165133038194654805926058954,1481077684479304748087340397420871680826315,2177975977126485902772918997538023001299916,1481077684479304769848595464308954040114125,1481077684479304789194360003107633001405390,265866208313645347293872394642911665103,12132988410529731263944334136673013703769332688,1481077684479304748083651012548743569513425,4753995645838190659735422770130,2177975978505382722511054544020046353013715,17841979204620172317440510586376062530946079700,35374939041074595559646182563781589,1481077684479304745669488776206011840895958,3486156429862948599618776079319,34888101789465955160890588653886424,18957016464546703474517293548475396634047945689,180795615781165130528878963847145593818,3486190283032686928780483107803,45191318283739038639238790670097372,134470283622853598205973222665727500704411877120989,134470283622853598205973222665727500704411877907422,13756440312278683612924949500141469481392127378320999848927,760349891013496713358481612170721859339046332064013281,1524633828094221988398912681936646853368802,1481077684479304769848891062580691320904676,957909106482239596032237279428649062292743148188507110,11329464629925234794331211850185091446995000295,3479275619725248328994404160306048305324989416,80353130969315642022925987306576409718616078107839179593882601,51025849581606124604633309079950461147110694036358281197198316,15701532284778240906555173642831264095823862765,203160146926385617152494324943089574885360097369070,51022130874357525932324882877979783748985337779916458292104632157094550512,168831509936067657213160416713872710643,615380728382023734243826676,609280023460963319224792416822842437291873608362994818565277954360917536508945283647735639127973701983221,669741501215052879916647627000404743658486,2177975978505372818992068498628552916737015,2177975974448871086384074403722880487005176,134470283622834322939572093274542684106821267102713,181246186805370930926867942350519935085506869861370,21294430418506025786934206514259845258726553107556761010805755,34014232583082358616608751840467900200392389016911309017167114818950372348,112491940945250282029788104443988564673469459999933998373608445,40641904107119963476604881577208444740759145829783553964014995625125977086,17841979204617657169872458670774923347066625023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16928928829825332925556658606051434317398643545776616518677431655214970095547391244302954155360824515360532086461172437098829198522268434932674560455459579551090817810736499690890105536074724823113525204170595774142621430851675711740489143802947234489172545470867008912216255045714053117413492328096002069706049148779895631854509777497894705968268426934052485734986556625711664381144535969434513000638498604837067555474005292967452324162117378085300474521514829165300323875049490746514036900421549666389052227606888912778166278257066543973170116501014773170931676551717790075052785231335647538320201029200588154489736912988112607050609974293342224731906863060034112986924612004926976303014711803584763249042414269733019271740646556229483590951568513776974600973099748528893081999888276217371176038291742481763462284534893355571830138150290325936558705323939609724309941161548397833051424075641049950848875629028095081281312580755900674101544038369540967744771710350317716450244630811407211393330959309119980064406427191527706886168460172208127996913397932109780202155772949827332774618009862416694559514542949789811309547500976123356351030280603318194492336109398251389625507658611813658473343023206371370619141167785023629621453443280663390133372151117000919794284136613734491838180627515378794050454568421899108089456026510039877814451834672634264804858268384435086022527829457915862603879188248586292204201271149300611447421477241460044958916395031029241150169276766460118523731688050441594561200153088729929345656474007293035509325120678816466719551754515719974919768875265260441548602827708849600321877270948145671711501360787302397518405937494194812390506040712213473159813271665888685671890978379667773788080211181777023704399474438593107806112517759803797154043144808093115769640606507613083350818834300997918162356092416940755144211285858722976419049338213481834547282160812241369743395364979431055631383893314062814363777696652453482391172975112016116551846182412051612963195355868209227005638254122738141955975851957060062871522873613262135623622371679242054255106704693145255218082819662132135003152672031633311774095516471507674594136066728588147959216586309756294113666434971282632281598199978904194803931912302230456819251900329944725648907502780709442748087165146908283525903743284706499818620635677653177071225236079519083017797800277692520926369727588643391171757371769574711570590051360271646631737320255572108337951619252935057038637332057692699837030776591958003423451749430274187191108192375216693396931148168406919711594087642295149741771337853012839595793532616500222337009997716835242476638296577791381515287329277747546946126814054199562508828479253318105279993362798569081836222182588364191657274386486639315315254437527213885881618966126871436711819521144327599562190892891441181021871261322387975759008682628267305986167350893987328760707579601011019777590344165845390879331613368449329733330285940194705203189815073303955987996649960434026673898017344316886844112421247653084197562627694292728961028780685524784156947021290116436819287361432386786047378833850797076233683024580345348002784789437903920657927060668424882085897932485073803321390281303998487895122058197928118839477646473125379835207719907149738469008627216349454748994393493337892121263254611061337106766133757439058779999056584665753919805970840783097796927707629746861115708741393179944423172663918041084044569981395964691347182534909698370511185045337738226394773039236353558589502702662315460216424801898650951996344730071660357795086880616178906497465024754540432046825342989258254430079631931197106852361153687840886177005637628992308788838044036332205915776785066339693598690010443314373914676208605038934126138230906462078599393440773719699342264861393348449944353740766101560959851438551090989347627408429053262757145888138647966945523394411636198783945546479151238821158009806343065141092346387261140091990848942929337833482087311171022743728882447752686143406230764497324036719067012855463246995452536748892328312331910150618750572)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2009098880077712182611919666799948358327304,4991683760158784831758849022985,4991683760158766779976407325706,2765985240126242700120788442152336494042123,28558900523671823842948875721415703,3049098839365042601410484820981386169424920,337644520323774535094610709665668275225,307103908510306700405644318,2765985240126242691659340722518060005989407,310731423911032703000910883,334986064332213170994989147505012120612,26936109630568790988305232090537000,8478221264718500142592347195507036472904433004163349564735793333534966058491806716680923462605866,21905774932366479032794878293679147,26936159180811654735048595537796140,329669152269845346316914787842407668781,186099059659946522308851758686101838894,3486190283032686908988200066095,111085821116661240477967007019048052404673902795931925941066800,3486190283032686928780482878515,204715715527669489230079178401102568500,20771703161649568810587267012697141,20608839766454406722777650705669174,170161792300235685547916077430778272823,20771703161649864030567636884462648,20771703161649863904442656183229497,170161792854836449482557498496041032762,22123722309989984618660947340798383378421685308,1269191417214487788624248155569015771167380030853749822,1484759985717521313234981093504318798254435116671835200,168831509936067656179944581406440496193,168832158973174973033452199710103116866,12163153803728908424166984909817487608299441438798980062275,20609156682731536332827301576121412,170161792854836450810939244587658452037,170161792300232058770511305335214382150,1484759985717521313234981093504318797822089552444267591,1269191417214487762702679437012473707062464680920620104,170161792617151962382486343483633114185,28558900523671823698818294482771018,3486190280671143353192761039948,27098388731363889594327795281140813,923179082040827708678809116324816585164163516411978162935870004306,281815159004974888111431009471082798165,28558900509164714061614321861696607,334986064332213170847415194915335707744,2341268975356205881826843506517890649463906,20609394367216570152444676750056547,329669314608361219262993334145736154213,28558900523671823951052871851023462,4536115777825301100790985235560,1524633828094221985981060880577807555730537,168822178442924711469954433257506348139,3288105365504759702577319156847,168822178829197066265543118548449270901,11794846019970925699045945540233237974024161322063559662714,307095052920141854283799676,15745709113416425623530898255427199928396520578,307089591692936976090045571,6228813244119153518723571763990166960690552828405149965446,18957016463879331029275642327433270256309116040,38944762041267400769707977877265545,1595444614258393909826642828961561275319319438706187405,20608176126610527227208282927570062,14808636769914651898049879282003444893468728464,168825992159932977289641647120147553425,310731423910997518628822162,20608176126610970003109259564555411,20608176126610970003109259027684500,307100366303112178083699861,307099775971259828219550870,307099775863050291860348055,337644682632591943587376195696091602072,307095052775991481835855001,307102137442643678263647386,307102137334557287206755483,20608176126610970003109259566521500,20608176107266976171547088184941725,20608176126609789285381154980240542,2744205839009490307674677727966426711334047,168822341306323534147424886302809037984,20608176079457992611257321358630049,20608195960244572039478378723548322,168822178918339627212551459005924940963,346284501078109287776368517517138795684,353595255054926325077339456348680690853,356918325044291887705864444377319972006,351601413061152224214249216136198593703,354259869052722055960056830256759282857,343626045086442728976826373774516526250,346284501078012560722633987895077215403,20608176126610822519241858456263852,24978217690749282104798729103309200132855962797,2765983910492469983417148275265082018897070,334986064332213172323515015379359243439,6228813206115516428318190507457458707338423374938097654960,2744205839009579447819987535072777515965617,2765985240126242719469357084355943376755890,1053712000310917601258002351844624578029231796629281971,307104202613185450648378548,22658951087114342696417313383865929538234883253,7400923368713731614709378783175899446572966125968778487310688718822583,20608176126610527281251490535316664,6228439048539856300174950613710634472775199605318345661625,29938074651652084873393535770959034,168832158656238136342498219862116113595,2902096847280285339062069531418030317345980,6228439048539856311063986192921388474684971556735734095037,168825992140052191743249101990615063742,2744207168643302669896222012348595135454400,168822341306396070434471548997812526273,168822178442924711617564414644201725122,168829238127932307132125065173004590275,168822341306323533114263102988877601988,20608176103640051210814790549347527,329669152349084386507224563260906675400,2880318775797345277400413556542397151812809,168822178442925920395665954895064505546,307104203477876579103513803,168822178442928338247413277145030466764,168822178759844615819835260953107930317,2700649695394573077033331588895350665911502,1559526750019393195851834950636048182742323980616703183,20608176126610822411142259299359952,1727532843273220897579036193875011821647785466091119761619768173520146503071825512972124691665,2765985240126113960406054371378305211178194,760307501042462914639459527770323053570053829772287187,417983469433201189500738309209327491455913356622196792773176302804,20609156686355804385855452085624021,20608176118145094740609528554331350,278652765851048009010009255104319790124779232482009463226500096361989608152279,28050395778109367388199121520620020823551369620980125710060028206560419032,319035328382785717596936458008040185050,20608176106058788329797192954158299,13069882289506709106661244257862042609959339197370539810012,2765985240126193182518036399291826097790173,92810974183005333942904753695566376666061112188126,13069882280005967231226294106265034761946449658709952011488,332930306953100022435680286525493626439483996199429579705730131982726528605409,168822178829195857339759532716293627106,2613538739745424577953925169529436359761123,2613538739745424579170968673429205325061348,30923247796990458093039029671270580516864870926976399026305486116008074469,2896652339551280122075861096601759134063846,168822178829193439488084274660925250791,1101573983068072052333496283645922953526166251266415848,28050395789628903723804940300043905764024136375175848612507921353814416617,168822178442928338985319062287992528106,3054543355125941481254251634837141770345707,20608176152002101293575647372778732,20608176137492630274954264406957293,168822341306362220511522323987220569326,58309377399796537507919085532248730172941037612522532448946639823912377583,168822178829197066265471049954463161584,168822341306396070434579619995169103089,13535760970107591398607031988624113805542737071809115856114,3298179350409077466809254386931,13069882280005967231226294106304695992638838489734988274932,2613538739745662274539876968908487766449397,40891873363220322493805533695614198,8141538270703694170221103742613520822629327571922811919607,225985959668106341922514903530226719992,20608879303149652130627244110650617,51023372733545067077726821124252029456413295524510847123692795,168822178918327540020624862533180988669,8656295139486635824315876960932886255928038138935358102782,1529960702877365596240735352364027015699712,5709671400032379367568298276867200077388684548,20609394425247961189200049207188741,168822178829197066265579147345468300551,2967431068788453814372965163949041799011592,417983469850057935182691926622460972989450019379888495639469858061,23594858167529844208449983543747379276386770191,6228807261828022420018151952133553789715196523744144399632,20609394405905148075365978385358097,307088411101210700731030802,168822178660827549368528462949940206868,19492234365260308427360169792809627636250975510,168822341306396070434453512603163991319,5715969485738374636097144160411449392857812410689209086244552587222298,20608354416571813961219041644518683,20608988302327370299265200561855772,20608988302330026666449407849274653,168828832172687578894311466485787073822,168825992318389304531473313592840035615,20608354416571813961219042181520672,168822178591464214605334802639930793249,168823639380556304545369207983657196834,168823639380576855989172765896904809763,20608988302327813021100954394008868,16414731488647610877392913737811381475231407397,20608988298704577697422607420759334,20608988302327813021100954393812263,16414731488647610877392913737811381475232193832,168828832479712428214479587197451771179,20608354416571666387266451968105772,20608354416574323276894607799196973,168823639380555094734105877816424570158,11329720558159832536891081115285694593410833711,168828832479736607321509974706447981872,168823639380576855989172765898783857969,1383045128544787517742678813202630687726898,1383022528828856267482584420665419450555699,168823639380596201753711564577745149236,20609156662172713110982586842750261,1383022529072274948903396352305044515986742,168823639380555091044721005688313257271,1382991287021581874521524824874190039686456,51026070266955068987073867672379911399624577623473592547417401,168830211376556345457056456729799695674,1383045795673804211935968257373326161747259,20608354416571666909717002950843708,168823639380552676882484662956584639805,16414731469372344476263522552994783884621389119,760274131601709990162997885070932859712667478692836526138924997952,20608354416571371689793811978689857,168830211366652826471011065236363418946,168823639380576856284771037636064648515,6228756366128245827882689518279592505928418699537828814148,20608354416576684784388618722647365,20608354416571813961203649018731846,168826154864920218476916159563933687111,168830211544919819495788401669398076744,8478221264718500142592347195507036472904433004163349564735793333291398871419848839531566750342473,168823639380555095324419702567196663114,168828832172687578156315582953941376331,168823639380576855989154751498395327820,1383066398788898234358889195698081517509965,168830211683569104191331274001427733838,11329464623280799003302975170260316043903999311,168828832172687577565857524239651216720,168832158973174971852734416621347413329,11330079958156435627065470083112909364315823442,152879637983541557536003960001718754644,1484698602648709853190521152855518489741227749243526486,51026438095824105625552301215087762551397992485158900293541208,21371818394589167087480993510150411520046252100471137607482945464410861907778235112796,51026437784498310580515791391303610691641549473440111240781150,20608988302327370299243185364802911,2520980601846600564886731445449650174106976,168822178918348094415889457843326426466,11329720558159832536891078458648250420499291492,1383022527611782966049514387902368578313575,168828832162799773877705534324527865192,1383003253805517209358668761623269954723177,1524633828094221989607838321402892886711663,56449927243651055744703283963950547734555169964449673557155189,307098003750571934491221366,20608661482532877578846217941032311,3486190283032686908975314673018,11329720558159832536898331718183812847806684539,1383045128463657861193446859416060966739324,233954513070112541326087055182798888317,128988849100663500943619083442087193073306906500480,4413934391851900094143008211803223433388373935844711570819,10397210101682742146919483008226838427341760294048488496518,12489800359626816159376453652197155524783119751,1640406255491621015933338638457535710752404711014866314,11419364577472276932325635140272584884462460300,383589347679646330526969758559354439318084574458688607739893121267617525669264,3005542694289365975941809600739258006445457,124238969236732075198467985150573839489975974501779,13535766957513041487783247082928853186325919843179998649750,175077936481225773143674942921602535729074929229486608685516445604769477184812983242562980,16822674329583750797323066670605994856407875528951773676943279567054056222324891032024827824741812,3424309840936423850709223586111680802214107935986646119444396476833217,996813546908629200443847764583251572806902237433535944,1882541481056735579946185932569438277785710734003238542283795345575690004122050037,5084341338301209783778959232718444063664759091651465691532560618459321066055300954102475290045662002001824013906543549951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19616910744219914568278634326520723664787943214700166207731241753173337547727649128324401657904861714291730232032415818732689279661686645649836985277344051484074135439174374621271111793505510988501569510129583756097110329343968605500341460430109890303554711643752413161956915231411520813937133825324738159320609148327541875371667539845297380662835140835848216362572628600908045309193166677351513763167250791016167026011553714903319708145845510713951098776329849319689356501048007736884943129020265700381007633871727219188704724269153983848928641596247025582294679142019398598687620953980553781856949865310204822243309282891286531269215730366669637664426465359763089963995967600014365376368061375766964194516427226213173077771824470019483226757693016429405116777152165809862717288744217859042761294301107793229279303669007272337313965734397623707050117838295427452316165185089447936000117905575891828068894731829178715193885494975755660140063709597002958337716010919256472604954448293783039548105944665512606835249969142929657995233515421616438908278398171917255460973725621481305353244434753046083739526835886606332320980279866824633860910695099932225381710941793390052771869967182871731691555234154725455014185516731041454583143438576454101848390805140509524454173653121515155231786072701636655195272296794694647307215338159310431036678263337217305726787861373073398570457951606210458139842273284119212162643937171224369994276157169895899189884306012564672070885424874478292526260687470125602875977076614025620982344250244366839291127890361262159427474073585719903858080692469981137243655314319141913537549465328919894856539443508360395718540283455860840417009436942408407140236867265177419019230424399874966935855309011840483558374164440614870746813256536921920845791934201903161072714161191778189104317805175417351960261185937662171854233977956980281232026231778926298267209813193711177600376737358347082169178377307071046604709571066325077593208582645122330797714967950927178843175783526497756518611490389991510852133423870349185544043841386399353615592210718811982583586013627304903311347940898227942749850291034878185760174576398031287471236409705911685972095897297495574957331082942686031632512210231462945918916717369830207046609412188260476956287435118138491261987147117138968461573492582418133356271215960492080536500034396169784813509676122303004289246061030789586508143007162208316228348215645001609183319744642952563674677002492385619563042872437818619971895828131755586191435078387017735479030257051678053852176452756047396046372390071392706516956809493260483754046784451022334146466409857329189124962358370264326793953276320251599698284821812763925123620768429071759405677272317889061340774744224768621226693410984146180362910873737080300488821707312802738570709316029605272773151742812532243573965173531406538986197430958037338843011627588115270056090975647804889959079647945051311928898625909808732520498573660130530620354075285363878734818328934560969234595040873841096778415102928142330873385676031248001819981511251184831686183228376834973707409429501581623977670093616364812867652491548505017586953483637026830592865285724528119592364381245909380678242066570360806528640793642294146971814761695088945397360049886096795175028048136503800800200153518396349464300543316873557465380740827830573207472503543362473540780478145930766608603652287889629681396934906314894651558935599147371933026788749562275501276492433367475742036568196672089263143158454626710900135918290946862911771523400397231369042403494936839814250390349381124857564450207969033474254968520747169120600764715316961192945452455034029078434772305278886797819767644029650351994270135264239640497174560446152629253443726081426089789112284100438309508861996492687248657143450154753859303396763977963310251494711191322008454073120512372474651476160852001430910616761522228517365348059929870335307717280483658079617046654157880184171458520572603493839415043069219536896118405185474015466324980408621131069501119918007690609557226523023875486455507579299458829)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126335220226595044318354034556258337250673411237072874667132329937273977699058349408100006,1383045795673833922496911286674719323922219,128983095350493317943826121997978807315475684499246,126335341702689976618688525767808678885920797220529457393838794230460809997104331976974185,28558593474646200765710439046487915,2341300879505392693432112137227096984854383,993840120935509542262750361063309478922276371788767088,8478221264719350075083031396661365799356370007116938057812257172419147947647519624954165355192266,1383073047606640496701364305445060101971915,184525911847432487184502697537793960634685240647636,28052054063329112185824351068933205805701630443085747666078930956031631354,92814810466604717467656643815788156411100393152511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1099563179500759887082552821444303291709288694844676865880867407122386094758529793037998758314064390361413650387035850946495834613375790306783753801604896825032323328515258830714156032635739010038798645419219058200220687634667803657054958203482189334013651141111768091738838194987592046475342494571051630438582680723054239919976497060466760360500721313506489403309266447431638548355316816246460536811920709619110732906426608202994930393261596470477812803915932535681157991511587125920926811759251827053847770561023209378755598979631897941553349692501414445542771895439302359770917550198836950384354323315821192341831122079605046661251271723025619629454974337101055150078653194798907772043303376138771434000500012040539691639610426458673122378643411334273449832953596188242156876466151793357998599891275595559415669930074202996256329164959181785596050935646319908167616520882670410419713137275750332948396200167002177498077815573707046723456365823249827061535899216531115325382827593942247313458018431127773909479295137984561045651471527241034544449265912120790785988959052186253678640522095890433373604839813768107054427595511655713106731751526866058809786140856694891964029047783582730815406543614275258118006253709266159162360554246167865026122289499765927415667779767608165741674644148513838955466809027998678634937347268233502100785855406435270953126730852741708256485333921749396380347133325136203258171163008311709509326867801432828662405379684637381489234299509287624337507261462073409041665603053726640964240194967827265801072997064838772846091457392279643736586292663998448501582936963022356480617413661611645578375153009993717043644583479714522286462518052301457113395593711262844000046128277367894255218517972667638900058686685998203151072194896180457669687352908670382915926720153849827885828606972881407763548978713237633473812904805952905070254547015157869962015507194062103830970929224818843708492587812403760669329801898944872355915236181500368710432595386187592830777707776974481712242906291204789514078024046892629403808905338631275451698688029128512741287537250537516952625434473499856242996961814891288549045901531850610107285537803906292338838504542566079757655986249110077027315440318362056537850157020663712962186584284659537220626898407010453400334177045842805598043424475197554947269870860444105387202415046535602499268889638268352880060375208693128880302978895215654811913109828689343219965392103457866262904028520698204110276214375797799836720640146890608770645068418412513037674109650717695468178710409391602103666207058343164620453766552650734540567628163569186476581423852489616853180584979617538671101502901799427899972508653642483873013300552368272606866220753176459811310606348645087244494734682873030400582377535540824145871450294260866748)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [63734749180280083954423586790863368767359552798172414930334919779973852259601148734147375141103781518784403185774,126335341702689976618931165287813034644072800356312634069901528530263675149434264469217584,186112527843532955501884992137462423859,51025530624960521464120721043710725979976553050573018920755573,1034938124096229549584418404968296642078415747496165534421436869001508631153551102297759654314,2744207168643302669898730823649586837332402,126335341702689976618391966354470021848179460054572241456428785641812863699812192264233396,1862103543870184208057420957484005037220278,7780116269236138526246260581853482604398870851585878596319610818995068469333249309774251126615838045008667077,63734712477582446807009367183866965905022192171573765608042749391365326252194735681294983247048583411890749809111,8478221264719350075044131497777806122267105495528277300794547200587053088658582610537436143526389,4660924548755921924652624894407291072783369531876709824172292211654007954699444854891381195258912699872748031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 42793015659111189590490448753036366124607331038267764789251480235461516898630040418184751816940548412289371004676103780563662958394290910127500628100191545780305980879485741544102826365899500074741554748328893822093166617406204687234295405226026911750413976616627003735206823453732232568738128909762935836697460819861862795251640044910175253120682612737901714598243786015121018189442436054027786300078142331011760345446056726744789427506096123308031797018348554475019395957574400403115144397970505767330684525402204475744153698820646058318554820183719261325832912923394591479604955085727718031527029845244198698740951588347106775474160488374163459651293920684979618910070201698622350307386444380828112906598777549130222865600723933796187513187505938830662266327622947282441299767128371393938856237861414941478041974066831589295304872939634396171796715330247142516113569555327789086703085769710731314723831195204549436105545611931796200312142300713362382770054912968015461842731825678552164689681378912988252163153912889659633427696629687133001751441238864400836522826781832594868488214435580169066727034254110371362090417022866322176865690313145943808836238129008564459207297325467062460327801237706858731797429858024526017375513384904670343173399489281752100975917306930160069216611891589257503400871904566764318081807452831897010443021469317179840514580530482920045448539119328588991541364900667234400508854191113203195386316394865483618374606244971911315322353231569912220147727152594234487674479887308903075393822963887443170157413429396899546478592640762158301287331329163421574051473098627576425482048954900459482823364758742518356083202362883425335345716409770088324316305743483064699837429020274100051331176116317408672321174161882110460369316912754788079465674492718529140808515760862084085723668178320418254029558055743047757103534631681616219108481771550820966101800875500156976710655779903638182550092052946045628104207523729050495247896005134259641181306543400286326324142391351051708488067196372957813210568145817509212929679198594492281897226644722378681284666834011087092101449077543130367482319841184762441987081365923775107831127251309906976340583899983384437116453292064421252189725949578362178741492270619840535986506354088860062097353040089550425094693458417226577903866187525583700000217566827451253645203984159761825754202453601740079501201246417908490334570761570579444364985908679081663920391465057795310405706038218031888151081658526300116095702325970892953890777195575283030497922595918416819455534283525062609434415088977820853412211840933621642883450752422841248259998919259672621742020538928617117720058829137103284408580403622821420116748478382684558530102457239613993017214770643836952536007713009646538037812742358671486025659500639649193629113032277992)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15421794641441647536419862258804256309511144027583369069437399706741711427429977924337,4209303225671085427207941595891,307092986236221281773495028,168822179037195174924086494043858674426,21410109355996627612303875006970015903188394748,1383022529072245182726847133567362114233086,1383073046308249389971553388144559310414592,10397210101682429669693364618096468105825363051162819371780,2613538739745662274538842996338700562408197,4150484260634939321266556912483236513785348403058720252940200396854702908613534474,168830211376556345456876202777435742988,4991675296792387603650521899795,32299597747191228926196019878072741198341819245299221675547383369497691459652357333795,319035490691580149414894858296334164772,34401264537855543892709534736851751,168823639380556299970540613720418296619,20609265654096875280908301063562028,168823639380596201754216011719965549359,2744207168643302652971260537743786689569584,168823071473127298031812763275416609585,51026070266942644126766716308067411241365398476937360478315314,3138925057058088516709608253903617582990424321631876916020,20608661482529335803984065707123509,168823639380556299970306422137990259511,1595444614258540921780472330323225765966386030713086776,1862193943788069388554101271488563891708729,28534831871618797646091985918485249988584957745353680377901104281776746274022151103293,20609146802171366880559020827517772,103905490894842226798173534278973340796489362759100149510975800389383554335566739987498203968021046095,1677080330746897808248715379322848914580304,1677080330746897808248715361297448577704785,34401264526974030852446775298761554,362235237889215553511820439357657326420,1383022529072245182725961725909210256089942,1393965402523471304006310629776643124011863,289792312425955232285892479781638382425,1677080330746432341580443464183580168332122,289792312425955232286144716545143219035,204721720061820352868215542090207732572,13738642069478586845173477420520518429256065885,204721720061820348293423014013020808030,1677080330746432341584870682783263109555039,1677080330746432269039729000787013244953440,1075146929833946595020740559418475547766326241337869742719042228066773429656198552013987295492074312409953,2373978623799628056933696275595872251290466,1677080330746432330696421738837172732207971,2373978623799321047805576886790792398119780,1677080330746432293220459254611807829107557,1382991286940432429068355738531046610936679,334986064332230098318223524869328216938,13738642069478586845172271741345897167610061675,134469480354989264200866245562246454287862090998636,27586176717297989831714265102951277,13535766957513041487783247082928853186325919827786835862382,1269190686240569109731382173437292262987091225825518447,8141538297741786932635045074559715362980520878933931762545,61873981044321439807453416566313419550358188043117490767930226,34015230206426758912354645398476536875148572693278901893834514057159353203,110885002915949394521777880603390675610042928219388400329761652,5715926698200338769422375247999433486161935065659845223723149066249077,2608864550120747935483519715594532656255646008358293164975945491261091541476811638,37565538284452585742155033671050103,168829156453515639215261171151498650488,168830211366652825142845472125181502329,186112528457655194267523779662409114491,1383003253805507340901335606369778986623868,122050195081689038321547648039366624291273690194815,307090920200847634854847363,168822341306381563324582108257927865220,307100366339009033705825157,307100366086776668247499654,307100366339132179008136071,307100070830780699791270792,307100366339140975101158282,36835133924359249272897684514317196,168831023108737699674547224665827713933,307072276311779122291449586858930348942,168828832142987897545842977010933572495,168829238018965774248747514017849156496,168828832341063142338777450707891528593,1383024525267335172404412955371638993855378,37159692092102476149758077212009363,1921983935365441814893565672358310819505044,5546274849882171405108670604181,319035490691580148676970977372747998102,168831266517459981466809246426545464215,2613538739745662274538843861062814366376856,117650714490575986461674514142132708249,1383045792915356880874062059966159030592410,770186931054617351979978977497028030124273209776965735020958622619,760274131601709977738940426520798799501780562817977736607847162780,6228756366127219933711201345133906197217377550692398932893,2613538739745424579170967214258515662480286,2613538739745424582797893814492394026378143,1400961865891750084465633453931906457913357092866270112,319035328382785717596089706510765466529,2314088921054947536124418528441896029135778,1439800539547063358948660137107611612725511119159436195,152879637834977870275556307332489520036,1383045792915356880875538051819000998339493,278531611307074555123553629724218478162725595301853755801224261227338516831342834489893798,2515536087546064871348135026471381078844327,1383057091596769389026163477521774577918888,788459602835187656066777189718753310342505359620222071514937279468972107086139325668039827247203486901161,418004362595005231210990716834974578117730843809817351879368614826,5387822153550211649570653840299,170161792854836449482503426709183734707,1383073046308536613822512094329457755562933,20609394405909428206276479025816503,11330145279740460148913507429269400848244351928,233954513089951017715420021072426181561,20608641630756975307936956538168250,12533715764336362283616899447336272116109091775,2744205839009490307674677673896842903823296,2896652339551280119654910368337110800344002,418008580880991073283141789010826659569981981391341247747705414597,16956450640766964412416076683910211004204870552159649089573869262706826335868147000899868866913232,15421794641440100938624570816798274572022496537196378368561832670638640325222268511185,184525911847426505658521665416365893502913979098085,51024525286934357923465181692281718816297034933262559499559925,4660951431707867569910437496658247378575346893610194495046413480707631492135865241965553142790608018477261823]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42883513982426590477452540810680321043025326679907701109775488979564227580686127939699554178995462368599077220771298556246794683891071458948056157307041865621957929945659361419751906494489519242376388561965718235543748704832403706515634030253317967221742913398523905249331672642203734004613437793031674461881769236880208980140469115804377751551590833912548178951229588614588221243237339292373359006085275254637646116904406842791511016420750477700016571528225810097042319297165070862627020071696698897719260814285262340339124176472547149832633453264264175328014640152244807270305194254609811058246104942314516687921411618577426251799648955492535114713575554186841626671934408823929661032347639662282892282329114178135373014796169270310290812066475253308781083823381480128570949065553850893156075511711892261124384315350181825057432613978198798279179335176820366703364922148669944021868702634784688509508600814083730059336384959559277278386185012686709912130635978884800703710631766626059139650863130628341655697319742200397483666756092151468254156375650080411533999215599541837514454606717563268298811748203584612602772202283466556270527914527698627173415677844119966664151611221403401517289890602703934198318351809180331321173307364275431360411926985596226443188206762963397080943015362517930333372826859162442558005988796447474757392138152681065195933426596853920041858987785409891664947288856171635202500291323392869250679453421046384197552733067360661913224318514102077655376483946969759439343210408208658272690851954038442584520466212730603097855633474321560254519484395925320705660826720186480177488388398699433341552100378600067392872637287124663568151812427463230833247635074042411108703499117863806613413825825354360148961714119306272938243359587872038039206803129111189689891297887800601642757976633354588883089831042049137471674453736563618465374522468660620761951994513764047435500484334834284851596068395594927267466705271039957230440077235356771097085482148037012077919931223143653006901711308886224021440150182357651174372457270119938937315964039958506269172628066607882901726939051850247855783307503744658204509592742548416145734578162305273295831573454844234717674585004838441382740675574398575775430771938333739955096578564212406323760632507011222224318935723488820489542207301379158362515759110884879429510909244216652567342709149604828061497725714410257169155473604155777558064103101508116834707920517623239932729238526759222126997791496014394346456627375672636809849782333996318276986871232107550811726549925222546464379881496504851340630859012990631308176090929631163038179980288065179180345061674631544316720073369724508410403503652620200774676225025574141619181338220368784729457546842288380063337098758507370384902269902626303125890155195929324241582291415118513969768216153099244885995719741316031258355121131171715667976190564054076520317737113978261880440754170777292581310020730719587411896676611295301206792602718627693482619898663449631978846620837781849168760941622192484008392588217353217605514529832747176945575226495323839458093769603623697293477437970145050175094943903793803191703199615270436867821466192564632111198444702885689817396664684874813898089214575770516396455306657362318439668906681705944077220688426319565868710172379951551846739381758562131383831491097918272578893435327023351405420670779769078328782771113)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5084383228185350805961022586939738557359845095484480116024370091665259510383242441707255902358263908836959379086487331981,1382991290672702872978116721380861802882190,8544983081807250854851340426921373764098215194783942991688562069707848096002561963582468599063727,115932833396581439060472260731498955558132198436779982379736994299019324878802355446089125744243647673,15543233657573111575786417155672302463504977015298492688127834931846612459267281134871,8478221264718499823914423664663628382468586644132775919661557490741335755266229471141481542690226,1383049783763627905085834028060069050197429,421300193063326619223984456857990594443818856729748150953324455381,56221468015601206930487964851338424316022072220897309252764401720774223137941360516815050957517996541973209654748,423392105265011608329347203592982962742787235858883905723826911250962358511096,2562385147830997682058330892242367252090460788797738918277870596358954689002441755030598289893800338055548232910596318715,8544983082802868662112502895276877064812076984695889284861994083018889120280370872152086911919615]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8080047507519225695017584419901021266035701165209001973246164658652915645061233557915148178181678773458413368457623357866862894280503911171625979542685488011375460438145198456995606774387474018765433337628905664166204813020371026690322961788925616867744092816075386854919140448258642697333418454004328103785470916721417264835378672006673436809092455505563118886298187959662675837401609828603757423918109861664233148798788784944458109682749909350320920321068502879492004977749757667552815052884308195509814487772183266201842565552390739544754983770421887792307007369792738728139627765321037779117272969194566571694250892380579523524052121016336587573298980267234968039347690031066638354657455513682108359964184216527462805509339802565811743651675804209130084097156579884262928980949671062763883214448919760240384800441288803836596637407893690562401931543466479609106694207763544632085447431551639063229811844373344768458827453454645676353662991596289435984608493798852605540318316851988130896461649607730090484237968076961399892029510558533099074156245273895903518986909457589023815288183168185355641301337081583426023245462344745123218693135824667490390450193184551624728720486632875866611647352168742899125021000201055065720642589160663964099837523780442529031302920136848803184288273986431535992223945377952584972683072490032169834883597550124075317309825876131775036168671317721956040177720723726096069986200847859062391172427393237249316761150691842036159034616075750568676738489824948529881596939152302426426496336207345135631920610323690884768319126865007537027876347549729648523803742235595070671609439327253745006589690918512882670386278706618662883711919223659996011490298610805529360446144586043939930330771778016631272848391430635080078939700031199602646632813052529087057240456775833705665614395582534513408151121460600601422042530115303876245281455858620537511749196475927815289115703094676391048001742160516722301241765905501344873559981065427385445068848192356045883031974628426607364979205976793730264032234366031334458899173036271952172047698958383001206739627716250525133312774260034839362931485453292616208996140599192497287136090446943126850751119797991528067157895136807622706303838144033561671275513204950683452099534346756316814452689566378041966191070875495478066845857329804634080514123299022394693491799965713432914455612127770715536451387603377320216085567221377991451239986905897134328401620933414795952689718409784882866925696432241195597079301496414220436025889618646528108122092863689181556083813006790258993223401282752979138481542963187798383774408632149725180324266450470440649134637446195778649575396578638943380774863399127457734815734531510846851319577517428827128310036842887501233754809300113985349)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2896652329409956463496635949593158105507417,1269190686240530964873964501295096242469909834477610591,16956303890626243173534054759767166534097303480979403852616592827243297181136959386743958049269351,127330170315546822701881995446479592154356073712307402240094683104085358806163066590045808,6228807258539153217645860507647953140291842187128839874325,1034939119228332498036428670002884324031809893082524914354342488844938234087510808444669110193,20609394343037463302137380635420603,1034939119228332498036428670002884324031809893082524947023443555248708100380828832484837926848,1882543280478546670279994071022536577381493335445187592242389929248003615602354136,1034939119228332507083679547085080933560908179354924763476910057039983797142448697103324653531,38182514128550851132673709406860088173815355810924632847910292184571083278268189298315388880636535112060641585151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3196686906372510758820229607700871936104367611351223828020751545020561471507020341981350249207185338846749027813290002565398216249281155625688322858095611377302734764927713877895622330143756440178121305611580450385562352233524140702161783622671685648134020917698783360993908572773407708441772708177661811435972763314052196382388001269599589443204558425869807686585931376416444453697320996732431353940734688514216011132675300896886478996688953238382486567522535581898030832255925685712338962905321698288940486305582070538124218207037658099442764722266161242502585854725983366432599476405902914931578679685239661590049517934973933289232675563196505506922898935533957100460105555956856716026460320577714957826360360156129479202465043681675797028848879719293875085895968593901611622385368574057753600273945289153126313239675816032268976322242622265594097225145435996303425021933726669545249890972253616842474228137979406551609831095159796399162144495646267920643801857384162816517859695709891980569103660672581421236047447374851450431845294983774677255427560454724515910231718937641687631166653452249118016260289951854793038391635454348154385232265088725660260359804390782951710445398083678914794892246201350825120395181447338261487799306957582279806089954327934962448052052190706996031687902654699092396276100777162605821226380190104845327929788547402560721252609083589529721858874964536876276201299704016008453081472768413707517923405005505464496112169761548691388283520243885112217345211145661081978646274370490670129678766536413933459879210954996298716743176706898958223662929005876472412946391309842973445224213828995740037118644912057736170933862081350811431694928078044352611227022324873919566799041820693886922424272422735777031341729218097441205766930701633296770023799944621607558641217723487708192207649118016859319437503095604545245254697558840084299636784469040061541915220569047733394041761035600255150893434652543409101753767346270702632609929854530508078536302848637027836924113947565005188090211388340247368933940627534249353257170375356830750478987642517045061910009557966306937762731195560246158973515426340567640394726133839399380028908323923312423594615477864789428127978273955809026836008702618988138176938383985233749463245773657334946865080457013941471354525483442595234523454058262777085032702139809395459084775545533625779802179008091511961101649104535706556109146363568801335492968967832314269886730608796543286035563214277385647182428341617788672837843118275732943068253749529177713625516374518249997721837056272163656951516103639533442617409634725434524499574991891833640791192587243679550352092224569204671293205810087632770008202003497391369917353698272550570735174769159331497773161220916304587042960819208750040807514254286198879790805777013664080097864)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126335341702677306889212484131211465335914293589175404582404163386337767312474637890332745,1034939119228332498036428670002884324031809893082614248005561217131510712312772139042394450160,73925378615654281432936530671469072549512585797289430489508085,159680383920212446636974131073305318533577556896146,12282960395664461306269412122622402863482624829570210812736427186852025007300787948960798780533244,1104567137484694426553825876156025743044744526155590143]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 916024429180656760544981300248840616507183639508206212535527327744223555119540766319323118339387492259847427833825671928351849717355863407575702638410322737873573965844573753954369010418884192285363643860320463764769331265221368975755125367499854022780625482065290001437994727812846839158783207724951892333044580620815735977647271115986941970256181042743392609339929870616912758320963279978164114045634122851571685026098678220887943698407995826015160904612770376442015763663734318012581251563150492522374696187919465537811921536625846921391400593979781147468588428095213174327638969356009306343128006008895575718634200293894011502649410803505737602805809567896441967186725529794070789244315413307592230245973961121749059386811998290519976393492644023593708238427203095475940936276171880484714130212596889270708291861099114798830750789216017655956495251543591299933149949820185649269787028646363259268395804351537521042595437277878565368195833833696488925748267483957500985647796592151188625245147200687007401161256045393100826063871325415571923314055033845293934941740353061561157967724056392323253406123169010418674990897620107073890955289431355407725798085477786179061033964782361772037120074421854017380325596065359280194174120713342586351655465497002871506921199669207247396508484408065703530872954036706568139497644070945726888955916773803327979876180757868715860987436625505402014829690093540569749627539996842906177932578633209374803754944517884711205397056193774568134643362026746328105590894000595952274903693390589609631643447423602711171795873819960904424505790872070886547072739999489255467900682232731156176006166127847736710169135306389726059984637123445448791139539196757601663057724679243356430717713877571252448109105784726901507133154599864589732696676630317143937248300722701207384995284764588077344439452155125356949603570380753137394493613622268928757789472251664416974014547476138776041481989314508053716780317113754477520757037099090050990085063659695118210293518215843053609852123843018589041977626097404798138463985256675811526995499299027049283886262157910325141712470982979454717288550826308789478889106461499741579381719766615836816401547671448458316755537344254231638450161977957162173330725851193777350449155463277034481153387456590962219345717526904633081893467377216378025395506583599401631793368827432112619728679177358188162815536484568240351148517450107147363837637695157139012896052860636818357104080923648072089493159423818725744704884605042368809466442104040171099476814090201941510241555216405041222091869373885614151833294788546068979015148446419482058006993547783037696426444721438110413130941206929276490134488206424752253203127361361561546866843410271954052313325553186425839369736305359976515973172693076092874736375450274963505430568704)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [229788842376056305438675200845265998075423926063229489224060769982067614263873,126335341702677306889212484131211465335914293589186309570991131710394497156457307140369103,6277862087835232906533306329313570333788481348337134742262,6228807256712186728414072049317721500974960202214840478597,8478221264718499823914423664663628382468586644132044366016064892179800817564013406184454410578882,69453588600573950557566247830662769900493068299427039330817128195768626118554623055009630128026266602,8478213108117974665492140071839370416545965500969786225426775543083994333802121185100598872386555,1882541481387951948770877393761270917993469873841880003285659553226966861141519359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17238001197859435595436703937055549145731575140932570570242246219020947288451972622968803565768750524413478656703951523946916944338611403372638554888159496389422109304901380187506729769171633421142890544880534619929167376006813407707194241498710089592847127755166964759051980214650322681803398123007300925849911236215709123507425777276270728336044535379519141869354843163027376378479918854285167664366842960697556961828180310262033153634927621860053166349458308900827302623560387461825289835704673852848519584301831988441390918163102124325556982646388716670847085311926813963830512579088890971521892652010465921976115172084686328344605931227337264749075634866396763633740995699423772710805841733806489015381264389517226883137951058394449212878380076507160090697925770710244639701195016397816394279291067942880822874256084118429538049131499272388431355316605363756332619966415073228503769735471510740403232268610992974754308205134465727832007317890393702409899219868163306440644332588495671157568658330804614928171920942558836012899074559647912747477232168646711483735439763670425804747442634281552044429890233865523366750774779659352166596815118336705365716116351102281116065225296763798091329278791208479435175292670754116359931464481043163072010652140976888242926402821502268087018311225763208222302193634483960560359530545759923779854854020694158676984829041003471491668798858507598262221269769085351875870011847924699197961958762759695094895956380852145503205589937242680052704424241995957469513844797435213828913908901665283337906010643465822902090349809636548794208038627919600016429376057521779731338189714211168439031030622399175513871348633482755123945982825299582587451982059793599442253196749890649119157701965629267051161859619272947223939358972397649857114783950473337163924188903596182104555063809617381509457226070257543836749808745345684341636312594555811104122837952843807949522667893497792531617524499140329497056681790509408128712602919431591239160249421171820825007069755360488933850552088220584012128294141604008232376343281480732046015031642206215561451007226366260167379753863800241966941541074467718354963484802210612863350237439215937407901272392360713359077419191952047698842726535676635659754942087819615519773929266256606052684192180994469183408246682890112121696453559928470004164163903062559643461196607671814836151977625304378266357263037217243621921478384760393810390803383690929864880621883399558842653033391054188115204830548234427163203979779533445389017397701188668055749184186238741705299687503077063999263433871057224840444560670143162680093303906413548854771689472347983865724103509583036902560448153729950906303070822746596867286850554138122341328489871848920400575346291668808742562383333985641828589734609221784996389987421918860035693754623612824063900)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51026389061935568016684303232460514967224499180136150891506709,20609394352709459542370817854024761,56100818633012095996471240053458093725763810081375547269615270534693923951,168832159161335813195014151857208175873,126335341702677306889212484131211465335914293589175404582404163386337767204368452939787548,8478221264718499823914423664663628382468586644132044098390782310060139148309787634212090599812550,23139521292806531960999096846136009537447424050203846525066593298778462587293537259550611032814728328459839607659941383482879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1048792641113733226932519225618916562489684447643967868056000732161634708369515982612369012773966828933327431892949588382923834042678389050848404844654404809646175483801850840183143998598077635252720517133125131958048265175379451875428359027489305978481597316206848824722380602583937219453583350956878930250679423204739014421462268804412202395025289022875088634760668480324597174438920770273934489808777678227994265818129142513840955477890998384758692272174900927813716589349874785186810757203922376404251766117258918603441974069289014732636392009983005323835808008717183501721644619906550465295835583711158055123335196227560021054103987997076366575065513397339318288144106602965158172407011877639081194907586409339515564472121930070232277564064941943373246346785190394741280100405291371415693384574634120667315954761841552362956577733868308386405911364611170224148225324100347783378510613269703335629282518397531545425113461731327552525752463539473638675920127256649170947025457066289710196634747546635600730385775151411769407589593445331937138087569179491210254415177565667886033524187758813511420489548093627735556448385144427598008758385605594380945078857735132881809889883708658710261055009096434571893011955218827690400428203862801588336253924940637761406767489015620147018684013940392238618411474455111491502736695614273328180994061855503072300733412219240804488843766515071408204120489646321696466857367740772915385754974473852419538081540004221543873720802184528939900289036038843422937832333911446054232706842355420715895977820728901887057111787936085721401148202997446303406894853520383739012471643488348284676900160227553212148512410766077565329674265382414878664805822304847790339422650692235335786911837150022140906999276283120076928983290249294376902305199999403676235249467257814210837146402230698436405816000776635086980197039136787219326428854602887248130441491645786793157568602842366000108217901971891634515850250734082018596990494941512308042383434185198821131836825586581720715192830542387128800971178923791916266683574479812461404835362734387101579134049979806202864988479124599369922125189579199185097691668412299881918821365255808092190359693940504037456169190727508476266004080516328750745683006720593773644570257657551518849036637480039160077469760264597436859658939099952935264873370838030586058588616121458560438222998120452888613826318819307528071246677837331156741895286823020211004975488139599281605923445486416119026669396243553273860721288429142542172881382735704426113199531634551473988612240703612940015673138152774962668678230547510468562718338303628468479410851915338298392191055965342135555470685291604050063876314957867746961435644700575315936428893607603856382739953185329028298860115106857156951896687110995430772359408219483012889158768866667138116)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15421794641440100938624570816798274577137975291647388254688008225871309473189508263598,168825992318389304384403792753563250357,15421794641440100938624570816798274572022496537196378368561832670638640325222268513976,1034939119228332498036428670002884323688515925054602774407356564117672485927319395538242219782,1499384813923884436800465239153433537999174746029761755088169777680145299942843967384986955739,1499384813923884436800465239153433537999174746029761755088169534112954600469512110402802135039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18369457768317275597439406753499612578394324442847403031649874278301466852786152662583324590752064361321137754676217047907247119458742145416159263289510717375480606902775310055189158572932943674984413283691369517792499132212041654118179746218472070310647543738297794324052593982473397607458089395446413194046225244061082711698519163383708446327246299003615100645981187225160592863908482589539857804011542516246506198902536341594569323159362853832814266112734295165740896829178638659526389717241351197316339514476246693544677660003186730590364967915460181246886618106065737265011476597628509202084319607179174343177632439681249415036947065321157871576200934764486023139277497079229159763940879786380543225122694019017995974580312741985897738681073232133294102502661011287960179537537386172249747746151244997590016037983929812750705864092043109145539522373439469865862831327856394839703841721261375656388327577827085561908901744471226307080831611963701782564590318038676015641435256673817295241901391881971698656762280646955128140884329475264526286699575062512229231134944772254922852925284805973507292743017995344329697839098305060732390269069151807262221294945927254069795416028091466833760358360731141663743808003186678724311493505163053823511907942811800464967724624942390553294702913432229993966688750709006748669972342245310722527309557241186514832085958406186253953588355186013470500715205848749663667401966083620996633756922632598916820524658671980953374330035243977639156537518043312022251352565370593215425411480136952542934494342952883135798152356134510722870764194832106358583551779211893759833881486499702113272237317692037866132903303253755729119364506086409032615440463074237657040051761750286185075290334505815310322215647435272954882838262352806208092138291328069904955303457927610450319001005081191295555445524191059001894641617054742924665188750348701143754931258952094553939519459058419786334159818278312340389454587774455010898836285843753667803090546827026048192099583139425937316910052702595080855590588102508450750656242447440806281199876036732041786683422595889889956742312621807396668040623266250617120149628979893397040482006466788678774668984528811903726232383466367625126014982975068532176150475053966740616649783338301645934117543199335013509881049166027862950816317496490694975241419199435313007550526892592618125790457143405818844584845652556541915074168473142528688806019058949907402348708852019160267676073609761803652557378114733726389600388903974862238474795222534808122161418401046030549016280334514848028966941974671683733618457354488805442545754692594505297086007118176102548504022771656365732796283935744392021457439421092070475650208964283464185111780338904118900658501279261903393111108755422376020529245744517595935266079553357893068)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1882543291191418571609444679784945626467589909324674838505902890873736158815301891]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 260 s16 12288 (Replay.Compact.unpack 260 12288 708027798891442988441358373233356244285283838967086094488757310612463679256394801157742108860813748768158675003194828548820261820275326968494037228037483407104172076520542026017624825535871774591618995144217592155295801010104618951660043247386487573917941461640399795720968694286291705370532344245791235661061589230537170386506406348967221940336749866645291754311779040272068670302710223672369147109350318341848496658070124332720709547456092905114636467622490336869999713359174954014244101831186193485481851866351647517092880181481264688754939692080753282785761456252393127286565014843432774515168930483638543213637085494326252776125867093766412092819337171003286338990928749662943450954654646451569636325620266243489362424230840598347365937721394896777742055640674596899317182401410372705499657956594637304342081930394312812877791200748140639745102461828927053006180372221269265954345844497749301741887408559896547755546519240296972927635609502663274214359715407154120663486691020964469994922497814318553196744314820392849618860041078272407100301795358419045285762337282678763668437898845734564625644093684673807420333722293156577339923917155138069808403195050669709219266454221474288235608700744880785460411918589807498358791966255812779824375885727487052102219330280711318665249240871879768370708507549745046562950240213406216785927505852874010898503878798947143185350173192472239534516989931508369117185882227089326)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076837248914535064863360711671906211377257302292114648072200 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12547
  rw [show get s17 12547 = 33471151010841286076837248914535064863360711671906211377257302292114648072200 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076837248914535064863360711671906211377257302292114648072200)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076837248914535064863360711671906211377257302292114648072200 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076837248914535064863360711671906211377257302292114648072200 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=55 ∨ z.val=73 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b124 b125 b127
