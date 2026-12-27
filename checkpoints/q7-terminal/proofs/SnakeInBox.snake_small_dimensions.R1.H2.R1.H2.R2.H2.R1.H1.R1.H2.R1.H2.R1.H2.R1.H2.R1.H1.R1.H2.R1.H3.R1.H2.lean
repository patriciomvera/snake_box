import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 18143082831881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44531361898505) (leaf 18143082815497)) (.fork (leaf 44532435656713) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4325653)))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 85216110813211) (leaf 85218258296859))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (leaf 33537319477275) (.fork (leaf 51129505521691) (leaf 33537051025429))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749201) (leaf 53328528793617))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704))) (.fork (leaf 70925010083873) (.fork (leaf 4227361) (leaf 4260129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325665) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34637770743847) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 96211495673895) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98409982107699))) (.fork (leaf 98414008655923) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638441930803))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4358455))) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356260921) (leaf 35738356260897)))) (.fork (.fork (leaf 70922862583869) (.fork (leaf 35738356228129) (leaf 70922862583841))) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 46734412128261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4391239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 50033081294923))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 4227405) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4260175) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4342097) (leaf 4391249)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 48934106603603) (.fork (leaf 4325715) (leaf 4391251))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133264076821) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 65426781003847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 66528440164439)))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 70926620958809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468))) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4325725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391261) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329633) (leaf 70925010280481))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4366867) (leaf 4391265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124801482776643) (leaf 124801482776611)))) (.fork (.fork (leaf 124802288148579) (leaf 124801751212067)) (.fork (leaf 124802288082979) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 4391269))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 4358503)))) (.fork (.fork (leaf 61030211084387) (leaf 61030076801099)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58830516477995) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4391279) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183091)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415253) (leaf 68727329415221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528305946681)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4325755) (leaf 4391291)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 950815326183454880137059500096)))) (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4227457)) (.fork (leaf 4358529) (.fork (leaf 4391297) (leaf 74225961426947))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 76424984682499) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311090339971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4473223) (leaf 110511187370119))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4456841) (.fork (leaf 4571529) (leaf 85221614641283)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 131405532487823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4571541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929289) (leaf 88520954912905))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 105014032031895))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1030033819615609698666218127392))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458746023) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 4489647) (.fork (leaf 106114751783085) (leaf 132503030849709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132504104607917) (leaf 133603213615283)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 4555187)))) (.fork (.fork (leaf 4571571) (leaf 134702591025205)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4571573) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 121510330736837))) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 114912858284231)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595147913)) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 128107132035209))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 120410416455883))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 131406606491847) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 132506252353743))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538835) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4473301) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068439) (leaf 135804116066455))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 139103053766861))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 4489693)))) (.fork (.fork (leaf 4587997) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4456927)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 135805190037703))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 138004750229731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 138005152948451)) (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320629) (leaf 139104664576213)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4522487) (leaf 4555255)))) (.fork (.fork (leaf 4588023) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493))) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209244749871) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 42 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 17046855806)))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064995) (leaf 15033172003)) (.fork (leaf 16107044899) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 98967723868206))) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996))))) :=
  ⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 123158187999296))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 15033172035) (.fork (leaf 16107044931) (leaf 16912449603))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 116561655005256) (leaf 123158724870216)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 123159127523406))))) :=
  ⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩,⟨(jointC h 37 0 62 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 139651802185806) (.fork (leaf 117661971955796) (leaf 123159530176596)))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (.fork (leaf 131955757547606) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 38 0 62 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 41 0 62 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) :=
  ⟨⟨⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2236451))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3743907) (leaf 3792931)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 29327999022) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 30133354548) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (leaf 20201340992) (.fork (leaf 20738211904) (leaf 22348824640))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨(endpointC h 31 0 21 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 31475630144)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2465859))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))) (.fork (leaf 3088451) (.fork (leaf 3530947) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 19932971080)))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 27449163848) (.fork (leaf 30133518408) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (leaf 23691165780) (.fork (leaf 32281100372) (leaf 18322554976))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 21543780448) (.fork (leaf 22349086816) (leaf 24765005920)))) (.fork (.fork (leaf 29328408672) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536))))) :=
  ⟨⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 37 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691395184) (leaf 27449491568)) (.fork (leaf 32281329776) (.fork (leaf 19933364344) (leaf 21543977080)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 27449589884) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 17517494398))))) :=
  ⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322800766) (leaf 19128107134)) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20336066686)))) (.fork (.fork (leaf 20738719870) (.fork (leaf 20872937598) (leaf 21544026238))) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22483550334))))) :=
  ⟨⟨⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 13 0 (by decide))⟩,⟨(endpointC h 62 0 19 0 (by decide)),⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 25 0 (by decide)),⟨(endpointC h 62 0 26 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩⟩,⟨(endpointC h 62 0 35 0 (by decide)),⟨(endpointC h 62 0 37 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (.fork (leaf 24765251710) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26241646718) (.fork (leaf 27449606270) (leaf 28926001278))))) :=
  ⟨⟨⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩,⟨(endpointC h 62 0 47 0 (by decide)),⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩,⟨(endpointC h 62 0 2 1 (by decide)),⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31073484926)))) (.fork (.fork (leaf 31476138110) (.fork (leaf 31610355838) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 35 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 41 1 (by decide)),⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 18143082815497)) (.fork (leaf 44532435656713) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4325653)))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 85216110813211) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (leaf 33537319477275) (.fork (leaf 51129505521691) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749201) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704))) (.fork (leaf 70925010083873) (.fork (leaf 4227361) (leaf 4260129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 96211495673895) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98409982107699))) (.fork (leaf 98414008655923) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638441930803))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4358455))) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356260921) (leaf 35738356260897)))) (.fork (.fork (leaf 70922862583869) (.fork (leaf 35738356228129) (leaf 70922862583841))) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4391239)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 4227405) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4260175) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4342097) (leaf 4391249)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 48934106603603) (.fork (leaf 4325715) (leaf 4391251))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 66528440164439)))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 70926620958809)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468))) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4325725)))))) (.fork (.fork (.fork (.fork (leaf 4391261) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4325727)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329633) (leaf 70925010280481))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4366867) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124801482776643) (leaf 124801482776611)))) (.fork (.fork (leaf 124802288148579) (leaf 124801751212067)) (.fork (leaf 124802288082979) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 4391269))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 4358503)))) (.fork (.fork (leaf 61030211084387) (leaf 61030076801099)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 58830516477995) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4391279) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183091)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528305946681)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4325755) (leaf 4391291)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 950815326183454880137059500096)))) (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4227457)) (.fork (leaf 4358529) (.fork (leaf 4391297) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 76424984682499) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4473223) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4456841) (.fork (leaf 4571529) (leaf 85221614641283)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 131405532487823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4571541))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929289) (leaf 88520954912905))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 105014032031895))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1030033819615609698666218127392))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 4489647) (.fork (leaf 106114751783085) (leaf 132503030849709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 133603213615283)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 4555187)))) (.fork (.fork (leaf 4571571) (leaf 134702591025205)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4571573) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 121510330736837))) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 114912858284231)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595147913)) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 120410416455883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 131406606491847) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538835) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4473301) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068439) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 139103053766861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 4489693)))) (.fork (.fork (leaf 4587997) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))))) (.fork (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4456927)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 138005152948451)) (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320629) (leaf 139104664576213)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4522487) (leaf 4555255)))) (.fork (.fork (leaf 4588023) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493))) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 118209244749871) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 17046855806)))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 15033172003)) (.fork (leaf 16107044899) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 98967723868206))) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 123158187999296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 15033172035) (.fork (leaf 16107044931) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 116561655005256) (leaf 123158724870216)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 123159127523406)))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 139651802185806) (.fork (leaf 117661971955796) (leaf 123159530176596)))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2236451)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3743907) (leaf 3792931)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 29327999022) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 30133354548) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (leaf 20201340992) (.fork (leaf 20738211904) (leaf 22348824640)))))) (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 31475630144)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2465859))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))) (.fork (leaf 3088451) (.fork (leaf 3530947) (leaf 3580099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 19932971080)))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 27449163848) (.fork (leaf 30133518408) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (leaf 23691165780) (.fork (leaf 32281100372) (leaf 18322554976)))))) (.fork (.fork (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 21543780448) (.fork (leaf 22349086816) (leaf 24765005920)))) (.fork (.fork (leaf 29328408672) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 23691395184) (leaf 27449491568)) (.fork (leaf 32281329776) (.fork (leaf 19933364344) (leaf 21543977080)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 27449589884) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 17517494398))))) (.fork (.fork (.fork (leaf 18322800766) (leaf 19128107134)) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20336066686)))) (.fork (.fork (leaf 20738719870) (.fork (leaf 20872937598) (leaf 21544026238))) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22483550334)))))) (.fork (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (.fork (leaf 24765251710) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26241646718) (.fork (leaf 27449606270) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31073484926)))) (.fork (.fork (leaf 31476138110) (.fork (leaf 31610355838) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,307104351286022947008974849,43893531317140859200334999466348547,29856974738307892275596510602104837,29856945013238511299420266272559110,36348583872420101510567642270797834,4714380351965818014967838674960,204715715923834479875035254791665913875,2795589178279578608743152335584827031729545696354209435673,38944762041267400733681391961640988,42512821916204311943080085215842334,180786690887057399296261342489443831840,180786690887057399296261375476134842405,32886730854116157514563312765433374896712696565802,40161567950068951842328705229721649,334986226631124635566015799560618381362,1644360053834124851059899494347431228936243,38944762046103104174287087970193463,22068687851214777970012097658523707,204715716399240931661029344854877540413,43567269502090665129625028923592767,196739373710084838569004015051107209283,4753999269073820604872522731588,180786691055414826934773596026428461125,180786691055417244786286724495748370503,3169205089899514502266808701000,271180767299607057586199107654264819787,334986226631124635566015735788138664012,140940972110,145237708879,3644650234838908657026756776018,36602664120129122504791,19473153499449085832813181545222233,2439314167801031911181859215795346656301148,337644439194149424428049649083057311840,3644650234838908665822849798241,337644682622678749505226878858565652583,271179793743935201530920368754601496680,24989711405599679413259709092335722,29856974738307892383682901658996843,146314006639,139865002096,136650199154,3347527697054309484932488564854,32027168942542960988279,146311647354,334985983202574757716887362800646361211,142013272188,3644632100508856551023087980671,310731422901973498258526337,310731423982984743921651842,30506011840789780518678424959225989,3288099320137791868688260272262,3288099321908733349556975440007,3723878398533872701730916634762,3268289863133344097525284802699,28558900489821458316007685877665937,39674790119581311752153971198857366,3169281252668872079474821173400,196739374274644735176464110541756174489,25962752094399687139706233443356831,196734912055362772280015408849320972449,3624840776063483376198047174819,1644360053834124851057981014944967000494244,196739374185455023761037313553412001958,2931567749578026538715247284396,24015403004543931401038843735183533,3169205088866370713557492830382,26936109646286007343011323707789487,875470296023690601510200566946201647216460725779438018569559478449,43162096766047774152942870219264178,24989711368122979023220606944546996,220668398865760987745790957904384790710,43242750948432238402841872903016632,180786690857339584946068513693184037049,244588337056218253521560514062843416762,271180037251692689122488069898568995003,271179793743935201531046476141237637308,252567355894381476621443718037472710847,3723878398533908730527130325196,204715715329584574506237204186199101646,25962722349988821341376621411569877,51026217428439573146002515154119573955907957744179712616239320,244597423605431250413191978365706735835,1644360053834124907879560590187592115753180,38944454997077333360948870497734879,25962752089563983969351706162401508,760349891013496714025773096096321950924712764856275175,4912455596463784758257670164713,25962682735907564155164629111148779,29856945013238511299404873109770478,4437082994599965164110731022575,36348465030176330186136438178844913,760341120219373510069379499691123885335545539798700275,180786691213871151963536491380830638325,289791500822561956476607493682885169398,38944762046103104066176506045403384,149533593849,337644439194159096572332202881644892410,311059879228909325849004238567654428923,311059148824479106845913790120268009724,34887794776707811614253449079099646,244597423605431251003163465779297947904,25962752089563983807211123655053570,904032306555553959086944797447808493758212629883982085,4952060006904763897976056320262,22068687848796335998934887491473672,41657524977320113908159717963498964063937754140940,42594189297145527381072347183255822,35374632025900666463176820036079888,4575714140242945341170752360721,4912455596463820795857493037330,212692057454238801643915383324452229398,370210605675735188022168430346980233495,44542568424457712653901311507501337,1611688954057889727386731081145503399940379,2753282619418823563321563877660,212692057454248473050364196373801210142,41945152189828673927506035142103327,38133366589275718217158620500136227,3424329589804749168920475707445030308054542324329608958339328795054374,2733473160643470340087429075239,204715715923870748239973569215937515817,4555904682500627811459051950378,30830976061325863755319075577106733,37321971173552990790660860997407022,22068856289649153511788581906420016,180789044280418483373714350468254404916,3268289863133308068728265838901,218009618266481634457357399580343832887,364893693692595524530553202105858855225,30830530399284353119650679734309179,2373977959347879584934389398718513078210878,26611551472501694331934218119287103,4476666848432088471460024291648,29856974723799453788243500499112257,244591987771101040273507575079801098562,24502874109260193320881697697501510,24502874146735860711267074377716039,5031294213457524220588436394312,3486193907448872446047302979913,220668398984582678007402633110841856332,220668398984575424452448907742681633101,3723869935167475475813290905937,1481023850745307100354381416260042962178387,1101580559825538042718301262144090851154053824177017174,30506011845625926320801133582651736,110356576607101797108096338200095887757124739273051,24015571422417713554258430401974622,26936099741556029352577140663914850,1481004570367263352856031381048371540398435,25962752089563983933327306921513317,180786690887057403723516010550748516710,362235237938739197499084771006273753448,134470283181828374355261384539073572209962262991209,42837340469862738669863241236418927,5268800961895575607762986799473,5189572799381311270169442849138,43486615319706200879726026239840627,364229079932416571308440481596694270328,366887535923986403054248095717254959481,45110475893359959425771834543509885,45434994447018386152554990564086142,138791063935,138790015360,138791850369,138791981442,41944676733798531495709248820711811,41944914447302065171209562179834244,139867361669,139865526662,139867099527,42269195287456958222492404841288072,145238233481,145238626698,145238888843,145239806348,359576781709455861038937973864737477005,359576781947169365753277156885713064334,146312368527,362235237701025692784745587985298166160,44218049870799285927118155486925201,140938350994,140939334035,140939399572,42593713841115384949275560861864341,142012092822,142013206935,142014452120,42918232394773811676058716882440601,143087145370,143086883227,143085048220,143084982686,143086752159,143086948768,143087014305,43242988661935772078342186262139298,144158790051,144158724517,144159576486,144160362919,147384471976,147386438057,147386044842,147385913771,147387486636,147384340911,147385323952,147386372529,147387552178,148461097395,148459786676,367552149684165356276360816226419544501,44867086978116139380684467528077750,149531955639,149534314936,149533856185,370210605913448692736507613367955820986,150607008187,150605697468,150606614973,150605959614,150605173183,150605566400,150606549441,372869061667305019767976044467540922818,372869061905018524482315227488516510147,43243404621879115461828206064210372,43567923175537542188611362084786629,168822665824880815809187060275447239110,168824612936231784131209582632728138183,43162037289307330768059620097659336,42513000181990477314493308056506825,8762595218031459531729805416698314,8762595218031459531729811590746571,8762664557181212124314915003830732,42269611266746657269405941041074637,168822178868777292876783065939612930510,127614650230198544068040666104337928655,43163225779453746131677400647471568,43487744333112172858460556668047825,43163245588912521484900635319144914,44542112777886345611356556604084691,168827858498169851994921370342022844884,44542132587345121000604190248210901,168828020777256139983637985154167935446,44461220852975272587126889360789975,45435014256477161523720047385776600,37192095212952838640089,25963197756440607443559670334099930,40242836246231619887554211526119899,32778889669979767178158737272541660,32941148949227127364717948587413981,2363089587490082194938755411020796789330398,26936753373896771997326899487871455,37159692081219635016118158491750880,2537314159353602726922352380637617653879265,2537314159353602726922057232732438301053410,5031294213900534324130001359331,30830976061325863755319075576123876,2931508511770125558515583160805,3644646608061341711345616720358,29856945022911246147996002355286503,26936753373896771997326893313593832,3169281252668908119266956415465,3169281252668872081673844429290,2852329916837526664636671988203,2733434475017242671953838477804,4437086614293784211702045217261,4437010451524426632295009489390,4437086614293820249297304687087,30830500683885788332523516058833392,3486193907448908483642562449905,3723878398533908730527935631858,3723878398533872701730916667891,3723869935610413541557664485876,3763492480381300689683561189877,3486156430305742534773857849846,3486193907448908483642564022775,3486193907448908474844321944056,3644650234838872628229737812473,3486193907448908483640414966266,4417277155518394959670354579963,2674044787859293618926168248828,216680227991626147812073671582868935165,4753961791930654664802058637822,4753999269073784576075503768063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4863465693450053194326669871271419815020977917251083233368643404007156927045267930029643200169148094576582367668344903034981138290333045205639952144146520865487419095277398165466530639438614515003203674705710463840797014066033900822284669168667843432869067091408678322090813273953850265942741939841567012621018700810651203608200477957717081343006237007958652867948843469430846896062728512901552396738918787711605778958082978235582366365031445789638954253591491920668242151263963532758817891248250830132792211860984890532053635718393653357035214176399385903726597313137469795754527314479565124165759350402772348993689089539754370060974544967727604420608199027405959754953272322625211397322024279156701167566925461155549244274298833112786219798616041521603335500136189921688949188337904846144581643182140910261104941015737413915634390563353144362140057913085581558794275565466259261171659243027425812353214052719163924254922111874932396591664138447999806944898256009263545093074125992817460669684893992351984977670707938401082194570788059139691319934862943144426440750065861820692804187652581176598460033193441097598174688081680505313194792812457035335048110662626011253785177354444727185329737980028185022015828737946099215221904816571630995435377157635840254143965100576133480666000784118171488007156481047651019470847612695604483846202844704615761306154195181039543028470821495647590712710218493874349910464904731953067406659192904659472253884963601470765830096787936049507573815009157384064102735320767854151723053914858354254598281740181676742607549010973744765137449437629396600892555547852141107428089265064271630972151496241518745226473626492202691815407918325251885100905309809074174646351454405856136443608318798719455185649689411107569929438272237281594958587113152717310316968116484282666949147000293858191411948336896242017506137905402041078186617563187028828342936384982677543624871168921191086526513382887163527153806520141623802365418906876250726638664979068074992487265285761133384033005398838093589507953440744296834723756074297242103259016624775729853895164573032129218924083777507358453152121259960023772890110244382525028449585558860566044048630306620764856236849613966248676483983411132289286513695807346321241082539872389239811859395857618807770104620301271526453988299903647493047895960618125616174186468674856876383708512948331113023039614832262481856935869937553952265466499326432855586557755964492592360992980238465263322721964925944093357349802717159062699926627098683912927203182189141170711036397670799209932882399571124319521090334377632721212625211259572571965519756282624069532060805014801227846111928189225137334950198115074725183995783143570423936870421731207550918400062722079853401014424197265091060153941423654257977896397023065854798072380761902378262401970249181410018739441579706014130749699763655579964505596457452276510715281161693579561703978772059481938808220165651155751606425865162429736931066211391952230733095031700738537536605002332007026606097523340578032438880778141143106024064541585521175125999179005824151585751861877245478617563128259210964098100162288022061549796101576939490391423260802890335659209507699501650709878422034464193489607825551001490173070343577801003951534253559303418423288142935936264470981389430766620438397761118296278987979345368511428552085972730630639460397513165429642935978531598315679408262025198378530879632193672899398966683991386609934123968378478764615903716955081127125835960948510468809880682823675036503314583350125685583394744193859868199131327227646355658612388688013626598362095450458997188795804290006437912783503796523933916594436974340994743446659343197821767274762416867966926534805205392204893716414514676758106639949278605425881227212759024527203393585282629688720415501613859856728176699263818816532380284386557941322788621236824827877667191332930107373313124730736429499991282205252481044437544803613855253094112029333044221919108842864444434170336308552217409549191461307858274218081853577457250336452286275521502900294501822385757827245547592811866798928748366042828499549101138146803453014062472533540658804720894497217709471589356396104152472550544414060960576697998869398836991880138044122885574223298338401231786006030156784226089570286)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3327718239459457803828834079232,4516285765982939033117443494401,4516285765982939033116906623490,4912455596463784758257938600451,3307908780684068547398021353988,3307908778618033211142551572997,3307908780684086572792720855558,3466384448673483194015612342791,4991683760158784831759117455881,4991683760158820860556136419850,3723878398533908756920509665803,2931567749578026538715247284748,2931509719957967308410813944333,3248480404358026903089242706446,3248480404358026903088705835535,5031297842006212819711761977872,3882421773157893877671758270993,4991683760158820886944415486484,4516285765982812925730270482965,4516285765982939033117445460502,4575714142308998702820923478551,4516266421989107470946063880728,3288099321908733349558586053146,3288099321908679299764377227803,4555904681762703998716461060637,4555904683533645479585176228382,215350837716757361802056450171237143071,4753999269073820613670764810784,4753999269073820613670763237921,4575714142308998702819847901730,4575714142308980677426222141987,4753999269073820613668615754276,3803107770711970567276613079589,3803107770711970549684427035174,4912455596463820795851050586663,4912437462133768681051288769064,4892646137688395506226247963177,4120135278462438794664872514090,4971874301531059630702224675371,4971874301383395579727426818604,3446574990340905884941785371181,4714380351523042100809141457454,4714346501600092891192249684527,4734189810446059357422129975856,4734189810298395324043813130801,3684259480983130226464554357298,2733473164185245202239662985779,4437086614293820240499064181300,4437086614293820249297305211445,4437086614293820249295157203510,3169281252668908119269104423479,3644650234838908665829293298232,3644650234838908665829292249657,3307908780684086572791647113786,3307908780684086572792722690619,4555904683533591429792578015804,4555904683533645479586786841149,2931567749577900431328611144255,2931567749578026538715785073216,2931567749578026538715784155713,2931567748397308810611199840834,3248480404358026903089244672579,3248461060364195340917863092804,3248480403177309174984658391621,3248480404357900795702069695046,4476666848432160529054062219847,41216362206317068411627154429088328,24014927634359034497631122274652745,3723878398533854687332139700810,3486193907448908468247252177483,24015492194255641957726612923617868,24015492194255642101850598434673229,26936159182022499016046890506031694,24015492194255641957726612923617871,25962722379003041012127721604518481,25962722369331634563314672255537746,4555904684271605314527447880275,41216391921713714539212265485668948,24015403004544226530929624579445334,196734912055399040054784000507092537943,26936277996459205673996728802873944,26936278003712760627722096963097177,40891843652658051479112226904379994,40891873368057206489992163032306267,40891873368057206489992155247579740,16414829489969283978913743081716961672618578526,760346967296467520820031565527300628196470016733811296,354244615838900883189965544579389297252,38944454997077481061004461380473445,36997412994932974555177245632369254,38944771949623418457329287430148711,270518505991866497554382900825954390632,2896563935180329289225474785376220488995433,30506011845625926320801142173078122,353584789282056866021444330250694627948,24015403025096113002293316307948144,372202987712335879953086845153663128177,285803330275256584802972368094839116402,108163253709872121097190598311940256327146248868469,3288206918668078472369946366582,26936753373896771997313699174060664,30830976061325863755319075576910458,7239232804119049745371730425634590856876680098575943128531986326590083,2983764622806425916698300376969265524183685,29856974723800339718400574065513095,37321812696675042520708286523019915,51026438107797457833998108786881445888919152082764960601412238,36997244631460116396829827500610191,37321812696675042628810070742700689,11770942771933746296432997688884831961569813430539111535254,3479275619725248328983523385117586881175982744,244591987919657472651178308204752179865,38944762012251852933385782236811930,38944762046103104066194100110496412,212690516020761455292052988652118086301,38944762012252443301271329315492510,26611719851690145441419647567270559,26611719851689850257485671195480736,2874788520043643710325391624171279861748385,30506011845625926573037897893188258,24442999813296436505318398341138542799347356323,27098388731365660535821866190967460,1017796326450756385323303527610906519970856638473638567,3746884554131760994724474461358798584930210473,25962752094399687247816819930993322,25962752094399687247816819124769451,25962752094407951443202838046872236,34887626399937359663845067264856753,110356576607101797108096338201424233487612941472434,3424329589804553009491244873540470740817804855769896495523575317336757,38944762046103104012139907586724535,2880193821469335973430541766318724724396728,110351135219755060580946622321881564847102153233082,25962752094399687139712835882324668,3644650234838800511252675728063,30830530399283615249887734573470400,372204367015233805325378681560091398850,26936109645077081523396694264648390,8141604095638547892120304075643675190909192072249525736141,29856974723799453788243499693675214,3486193907448872443848279724752,269408099156957676643016064043400891730274625375015635,26286993318060046824709804441834197,204715715834672574343773432228915319510,28558593474646053281832053825868505,24015403003335005581424214561460955,1677031141602648649941253492991042658636508,116933333969600480352114218839570596634801348809439,348265037206907844846912664000298029794,8141586134879372922817173994998779313848241154857617167079,204715715923870747649659740058528387816,4516285765982921018718397141739,40891873368057206489992157663498988,3288099320875715681430851162861,43486476661956663344217073532375790,24989711445502495691966087917867759,28558900489821015504077924302557937,41216391921715633288841700593537779,37322139533397595678552304642298613,37159860451945310204367207345001207,3005542694857550762757587873009091034944249,38944732330706457938591391767597818,25962752021863400093087530986476286,37322139518890485843187749662102273,751327671079381300143742187551609514912241527158018818,1481023850745019875295676635358312045744899,180786690887019922300633359198328099589,24014927634359181999515117696553735,5031294214637899650934769095433,4575714142308980684023291908875,2874765255957331344826623545279516888077068,11329965592705742302116361449866802615818326798,116933333724601831631168808249794883836862996288271,25962722369331634437194090674426642,4991683760158820886940388954900,37321971167507623768772758745551637,341258444614200906683808091031364788934652587824747287,2931567749430452586125570872089,29856826164950110498593756398719772,29856826164950110480508988338770718,16414829489969283978913743081716961676645405472,16414992826172372786782687032019830715854656292,9024219817992744870435958954572464298066815942094332924716,3248617029061636549418909176622,24015571422418008684149211246236463,30506011845625926320820933382345521,29856905399157254167244872430818098,212690516020829156466243086382749717299,41216391921714895419063365491626804,5467043063247482092334091998005,28558900518836120564490371102413622,28558900489820572764194761377583927,2901980534962489597410538748409165874565944,4516285765835455165716335203130,30830530399284353209722672281719611,41216391921713714629284258033079100,41216391921714895220887385137386302,25962752021863252519134941309997888,134470283546630348015702813886870229444198434116420,1677031148742631301095789977472634523882310,40242836246231619437187652528804680,329669314608361220295993045049566204746,36348613611995264138558121526694731,1742442458415038590909604812374814252602193,108163253709872121097190618865302575331717933470546,2931567749430542671314674815827,2931567749430542671314674815828,107672989922924603427946649144337168615704443799778809363174231,337644682622688423272516633379289797464,180786690877146625427060665297129739098,2931567750906282192812317610843,13471261792859106092296916727057369904702591836,3248480404210543035688134415197,24015403015424558925480083706876767,180786690857339584945564070951157764960,36348613611995263976402144514282338,22068687851214777970012093631697763,3248480403915305045320213468005,1742442458415276322546730454003616658527082,40242836246230734317731287641002860,348928272010818129802198241841128772462,30506011845625926320798943149822832,38944762012251852897356984680977265,116932263533857540553692416912386727294233739727734,25962128096456822748526503732974455,5031294213900534264751002129272,341258444614200919313745958197302217302307576102359930,40242836246231324307301269463536507,40891804034950016725963358953182076,40242836260739172444787531461333885,40242806545342526317202417183527806,862311080207371770828475226045567417779263266879826537581291836289,204715715527663444600999124053932512130,135038342019,11330096293040006539402480719477573655202960260,26449272401930183902095358774317957,1595459959802725429652189596414422045134519129371415431,88431287059663199562113333663126607758584455467912,36348613544294680208219958858781577,22149421319798314014634923115418509,760325042764502878118666943635138064990374922629452689,2703965711783543760327469994908,397739251164516792961962911,446096283949101959950209954,271182714529760371142984030935738749860,20609424134604552020298616080470952,3451291179766475870537468355874931015435163938823134470763126951809961,353583896776798888393265819896591225771,26611551472501694385977413647635373,1030085803425866628615685379005,11683460271360928952060639893885888,68590496622434250994939728345328165345083319327080971131419924454726491975275160610570767985532328552994877254446371932217642042932190616030989799228903718461698234774840428064264739678809502132243371007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 46606689958678636950850890964876042130387691431841449030966771073762749052286495772267535545652910400059377984697858462829230603228542675704426323576918448967418979140087730125598717131022044256405922990299127138073214220555898200160290210604818955317909835417900262552562897100830925175325362310863208091819495051260597134480404111078172212307168766445411345035084776556127501386741522297690887732282591473199731815381168910968832896701575243226730049680472693158479646711372273191884817477173229440441861395839946165924886363694533351568481596504157157408126583812360443417937279963446162088102824019811887953526640786822876502537737972874966922796822064225229774509068320476654950916847552233581375169734555649397294688286031104517866201772054810230831360164720474602956854243077492659746044417538223293598751804390648388796791901351885637540833640247505618418344359648878579256493563767286388123611994636289757681249669996755319780815332706092296109607828576459637341767690615334063468418705263132210606340042828608928821865267970259418693052094376554986917733663813307387384430835965043269683670145174654863044620986558933275588923445740582409808025932992440844771763194218508919434516266750453591120865995829883884210599538820901590628106548299176592248313279703348120854552300483864400847994074623339764004758665927863295972565771665664566615273394959936838609025557572195207309997661035446116784677255607947226799939302900023357309561034181318323458617094154338222662260881270933010213929277662640788284822942102155209638292075978087259538040141392388532141368224107781916495744331699627122195036873245716831583265687172778450325192468438539615112689643089420640867963242633030692956100882617051095264370884059648066906064267108164508964600403704888566657007116431255407187501748609779741510093735853497603648855339023193370055558024737281769475010564672795159781162709811897718434225128407455426494502572831690997090697132048942626627131859708263092253569407269482804436185436320298713866959276825483301612166229531721095211666634317927896789367069502602704602161340006518144511971589388040981392639710199538571165789340056412738758126807125937517755902602371728401586187922896870889004653998971151208703480883742590794012824419518597715348130772027119318839339069931349751483836452320208836202582071763239339396701576867101736382950582194941402372333267740216920273470234675963124435516063652875679649791234640358650260779621042688655407226706994665151365233102837041226748034552795340953302565906578097427184480299106471484177149029979472287858102041130789318320235277918509235397542733708076581509432361891442101871399163015933345199097426727039424548100615828226517999649969203108028182220277953969771880891648126592180748413411973031683830839274764547851631953255439134108422176412774053261741947448389958072638625359216187968160127657344617669782261762165498224253225620018588358535721539510827764971215979878472421020264084570282906557316551041264668912434124608480264713819491595018399095523533000359793823966521898435411359972725612035469536922114101576331869503518857352190842369609775615056010828945978505789393917770186643859010809845546192244653626694350063631343492653979866888555748340686049112920078980442670777257484647992599757139350933452857154608682381073193202549372783144477218223179895950769292016112994157391866372513424092771731834105622104682606007181867465528024910378106549521397687230860922066715391169853240703764753821082173154417161938454143265803628441950428360862319097880750226677886405413659528105434508334656350544754429082873087300966269803602336603011986994872843700905543631791986647574355878881216564928146985173449941784972287504444717912906990458567588153803669586011609598514123360065532829922295698213612227700252639775340472087887333372700295083479403752188533980065761663754747650086536306400754137346647030028612589231292075029167473738)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1101589333251067489066889520813367703064002036593366051,52093929536524157817933,244591987919657471765212080543328801870,2337505251030925999026462626898,86177518675,43243127347496064133614159702168663,1611651070329456825902422628406545120236646,289791500535351403848500148974770361448,29856974723800044570495402229896297,573444107586081785208238722362527483374141919475937725231648880648052400901547688599213936512822377813107,218001829662727834747198721987784578164,41297402677987046171928926058321014,26449272401930184010181749831210103,236968727547448260767086522290024252662352056466834517009813836924,7405832655303098032851550218666524904986062293192180733054,289791500574969112473386983034631885954,446104400660633770826765443,289791500535351403996074101564446774405,22068687926168621525962682699879558,1742442458415038590909604812374814252602504,180786690877151461277913056608269046922,337644682622696886934710375181049500811,285803329829580036330057194135986017421,148885219146676952447987805693319320718,29856826164950110480566163481203856,121319087369427989526499044688662689905019254314130,3054543353746787132508587269448883001824404,36348583901434321181318742463747222,29856905399158139737067801688937624,271179793743946081863423007803809993881,200727545634048443732645679314963469467,7400923369115981050262534844500032091759692650620798788935593362396321,36348613544293647100473241506714786,993845963730354090201080174089524756296421469681980579,36997502145959059028320866741261476,40242687689799242252957645939315878,3169205089899388377286107468968,180786690857339584946068513695331816617,29856974738307892383735677410907309,22068687852419423748623281525494959,329668746621658110463587248389175547058,24016086405474498940258565040116916,372203474579310141894088338353777874102,24015403015424706445376282910921911,4437078158896686718790319641786,30830530399283615249872344632399040,329669314529122173022133540928552867009,3763488853013491957046961411266,37322139546697403061859105378800836,24015571422416532836517127920325834,353584464743682867896637870471059150027,3005542694289365972313261200416700790412493,27098388727737259745465289083917519,3644650234838872628229469377745,29856974723800044570455812294874322,13046170502201543743410023302569245081415803335084165371095,24015403061363887770891570612671704,289791500624483086086589599843102627034,22068856289649154070303106226590942,29856974738307892383735677411693791,4152127990820226573958276153550868164364326363594021326639509989856481,252563705030939839788697532302248219874,25963197680277837977869680838186212,309730732342969082876227689542533977318,3288119872614595078127415235819,24989711416483701102559725712348397,8190643994598696187601974161605256366910374977995456976112,24015403004542750683297541253534962,41216391921714895004714603023602931,24014927634358739277657348667315444,180789044280397931634582743388680099063,372202663164052316589805480618274985209,25962752079892577412450068075025661,180786690887050145888953636101090940159,4555904683533627465186666747137,2341309521597240974910751986740209737209091,348267877318712142683245419468543038725,29856826167367962137818616701555975,351586159847331051444157930458828608777,269853892192079511245992923622449026314,29856974723800044570455812831876364,353583896776796470836774495817057768718,51026487198542791141874726225649425525028707017680995911308559,354245183993957793293813470082250151186,36997502145959058920225662143010068,359053624936848659371365655,25962128092829455029901055595910426,28558900489821015504066916299674908,455767690506018993347859743,2703702151933648721566110946592,220660610242190476886619678899851105569,4912455596463262281318677255458,24015403004542750683273349849847075,22068687928594884880489552604960038,4328145468409266096091802047786,521084514452082658616743214,162184233775764140360870569237741704496,13437681256222925482800001733830996964826055223531479700790,196739779833645886687998519554443842873,2931567749135250637747737105722,4991680133381361948492717266237,24015571422418008792240001423545662,30506011840789485172579668501763391,717515520338587668906927355420782432123262434069992700755181081923,29857420400348812579478538015905092,318370714077836973693259138017022383429,37971087502988172222401559665481030,26367786158194048610117759833052487,40242836255903469238423998906766666,4991675296496897394107794232653,40242836246230734011416126783133006,22068687851210498055109441380160847,311059149052260074369877943639727543632,40891873363218994166102640828257617,2363089588220248940670215546282897835627858,38944762012252443193167342312887635,261213910021372086444056251403991979348,903433027524633695779222342865899965286486372205385270279874483543,24015571422420665123382216477939032,24015403025095965428340726094665050,4912455596463820795849171539292,1592496034794543162747830597651944646410097406952674653,108163253709883422780904807339041339937266977936737,269412849394183482057630422354510742272736904391791971,36348613544294975410161736666748261,4437086614293820249295156974951,3486190280671449630956797826409,26286993318060046896767398479762794,289791500822568000662839593871653606764,289788985605692233279457030375621662061,13470597561009150968050791407281576255758308718,2901971893439053865579837921443282954589551,271179956122074826697839982942993782129,5308422302316066243667432838514,40891873363218994328232227413595507,38944762031595994230822947792098676,285803329681024809187524107456795088245,40891873368057206489992154441356662,116933333969600480352173641170382078465030152787319,29856974723800044570442618959861112,36997413005813749779671864846849402,3169277634155644630609611986299,3169272790188170816862733473149,289792230989302851790598324310127547774,1101598097845098906585030333685321825969498710929839489,30506011840787713942842035893081477,27748455833809861944499745350948231,1611656387241439965567094979379489970197897,30505942512520360158487805540701578,957909102869360940312429130533429382574964507863979405,196734181581587359190634474882099352974,3169243775968373949579543352722,5387822154583283352093532558739,24015403025097441311990608369849748,4991680133381109799686920508822,2896650335486922270927977336381814061733271,119857585710319015125355296985217002404918193132952,271180767418438420582623331999615292825,3644646608061341673967591003546,38944762012252443103079945596605851,40891873363221060651772470755104157,26611719851690145441419654010017184,271180036964461581655187122689432393121,40242806535669791468595893700564389,40891873368057206652088755677861286,9024291662490232695854643721938802666115262694427974735275,24015403025096113056336511299524012,3169277630613869768457377846703,4912447133983083493446827644337,6794577987854740831413374264273098843541893816443281488652557768988084,11062503686205093260427672151650747025093367221,244591987919657471765212120125478966710,29856905399157844589160423312856503,24015403025097441221909818387502521,3383679019506195164679838232448158383390542095068301686511282872751548,3486193907448872446047034545598,25962128094038380849515685307487679,25962128094038233131441306458691009,30505982130228837633523022038734274,30505942510100884917547477791118787,30505942510100885079677064376456644,180786691055414826935007816193742738885,218001829662727834746766376423557010886,13535766957514602855769062437009804349227656935853673878985,36348465030176330186129841108850122,36348544277686380020871756803511755,136649414092,37321971167507623768772767603922381,3049095516132774056459739129932759820211662,3005542694289365978359956351844898689717712,26936109651121710621469832621757907,271182714648602611815201425556213863892,4516285765982884989921915049430,22068687892318255800852101250422232,13536521233394418216491072895223402778407764811940005615066,4753995645838190642141626111451,305743048296170241419773709269246285276,4536115777825355249546074101213,54455112777958980425182,27422946905149826026989546490664415,309730732342969082876263718339552941536,21905774902143333542426947486848481,36672854840491327065958419338991074,36672854840491326993900825301063139,26773830558788059699021958279697892,26773830558788354846927137632523749,24015571433305572292444159018800614,3288105366537777359709937374695,3169277632975053047279622985192,71783180026113715598324720848911570409,71786344200857757136093960369428600298,42512980422099431470921934801311211,43162017529416284924488246842463724,3644646608061449760358647895533,3169277634155644652601455580654,24016086405474351366305971874010607,3169281252668745956693143197168,2931508511770089520916028691953,3644632100508784434046025897458,36672854840491326993900826643240435,41216362206318249093302270859580916,5268813058533514346204580943349,5308427139790646515001352918518,5268815476680301485040866629111,5427395123654208079483262866936,5437269626206829298261298419193,5318272621038750063339484911098,5278658539781617894542712935931,24015403015424558907461287150884348,22068687852418981315028874801878525,92815791955315706860669404624393701683093110199806,22149421319798166404653536420042239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 761839685278277636666716605317597044600724763392014035010512346692618935425866500409947485208010372418651252349651584948432771741717703776759199425549752386826405988357268732731663822168951646015999715174101968535719358162599400271190167912809875724688772159095941156439611467769856215896861063618233189921342075243714055969307761279843777336600203334858715112608338252678749626529778047509410321548173521786174976192299531931978121012540705007857989992915581364699035749790655479977582142321562534116569984457453368444404628784503620005402310397484859742982512937236610624919166584014783980575970356694667926533770088483554814124963888672635893893510943358777770528265068609794776846686856942344342929622102653965366763127188161287623860762927881651334058467240648808064617550321599915269532136043271961414730352959385083548703503420466272285140783524258750533606738217052401757282119832134702645834349079199697307132750493470402791112506681717788784789545050113949748042947148560358283321468761118282858261874729481165653980556604414102727841805089231575356404248290630763888617691981587016560758980774326406927139541325867694414773552803172859058401104397083572690667443649028566121918624801783259435474762039144447483480530742050681554193699959183246636623891390706839461306434019717015920986263966299192603625813885268703695784774380164911448088676470973808250193517740879601751645717462221840561830358908859005547297701819365523248663253886852260752555958144938459937988812747889729688676184049339514499126511860832450068635521958304130526059634929819536660144294486801023457572463406404829966235808664015776017658204023710568906174035289329332145456174331180713204431777852504851212981744059818391870926719869279769355358193940622176480987755452883973118931605688590995531393461525557403911346132900577197593985258979640685756506277770224423692113533049930501801173294912166053324746908454535723858889520960827850426041948730447162980634761498282806540573915016750303287646408166638195214770018844140347037167421875470688841312234904421452016267481410796166369303097066335517798830412001211418757277905966029876078962522378841407240467150021252796912840238402365887936914844068562543127495786312433228736058332687391303652308810452641092813364396448497074346318200148820094750208702303341523053899597211002942259811284349750553427496869385748909464452734064549760846927129185659990948144316410581880866578353029034362600667257477958996320456824631514095816467502849113907026391950241073818766433734078889736086201480954653658328383472918797207597840302535994816149522199306634083685573045063761929413585479779607532297002310802141796594234988088282938641521477483549156260542608119271674603934987065089711324676679764896366511176438768770467903405632827761405366353334164590851942921547578896215406456360729807828192923608546449642722880566627628022924708783279670967467083801924205725526021999243551174831314027863585482521796881065976503907390336441320614234983027781187916093459068895675879161269370229665420966032746197780320519995440249123745564517671775642307135753051263894360314765915613009204734307862173427965087221301530388558079113022897492242656184943193592612096266095449325613357305295114477834270018917865874223044342759376396787143722917503082813818497207459647286532968344960580960860548569353075055708921103322692753433358914040311795908316030803786559744823488561680490104931699025089423376179317141968003077380573595989448230473645373673091610962429153605388043991541035082512589448815864872880126989378960547486832617415539178548181358754387111995709267241849366627830113894992755321986592519493726855567819221404494150441324422478817283043610512074987470669612725453434361678171679670210106051715847401260851557535284770769926993265589956102025430043879483115976)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856905399158139737067801688839680,24015571422425092377995300859680257,4912447133983047440458673821188,24015403025096113002293315771078149,29856905399157844589160423312758278,24015403025097441167866622859056647,26611551472500956390102687025763848,20608176083081965570449878471054857,20608889255036149900346433734645258,20608176112099727232273299628496395,20608869445577374511098800090584588,180786690887050145741343654714395563533,16414829489969284127477428128339126327112668686,41657524977319446616675792362226858838780171884047,1611651070329456825902275018425158424860176,14274088619335996136739946431877354068587582994,1652315302430981793917121879517798382528120207743850004,993848156205877428237179536917616913653569662451258902,41657524977319448158416254658033963592196535981592,32887310717063413337113088666322112093838343509529,116932263533857536659232071598319016421005533419034,87587343791331502552115155691013480483796683720325065899284002,48552154674371923908131,528338069369770433664980516,43829788191502278694437,55635704398676391728678,330041766593454182076880423,26773830569670458128924066040616488,26773830569670458164952863059580457,8762595218031459423623622881809962,8762981469831269181649889574098475,42512980422099431470921939364714028,43162017529416284924488251405866541,16415090826825213277970147000060725303100577327,6228813244119153518729555886327604694131897564620474226224,993845969037969559076463646693601009167681156938831409,134472424723062405850555017358155648994134124172850,110355506171332270396523925940045996997198638978612,105262583033126436868710354741890553928132723007791325388052022,1604372926958157698836743419768482128931013011853153847,107872386159347065404812297706829627713147262336835170689193528,13046170502201543743410023302569245081415803335084165142073,43242939167307185580800907216590395,108524213413721982187621044777635611778373124200003,21905774932368840270103697900541511,2221506863867792269269239825649769678378568,981873342138933371906910622617085846730924689570502217,999834471996949269997412914947550249691740590290835019,24097958833301447425773591923267150,388070205934956382462776913,26936159162678652884555691091957331,29856905399157844589200000361731670,30506011840789337598651277476894296,307104498373771494882154077,696981374021534851088436015905430244169315,200727545010089186199406317931283912292,36348465030176330114072247071151718,196735561092470090461634548468449580647,1005799587227802531683717535851723188019073313195431529,4753995644657599039016400852586,307102727558389216710104683,271180036964461581656322210144965105263,2221506864029813853147691788967612498318960,194750936535881156862761511874672274102826211317364,22554891214652225171886366141912693,180786690887057399443330880924664698486,1595404420911676969007388216165292910117578776242132599,2765985240126282349265616979947581249820283,30505942510102508519258547728160380,25962752089563983933311912147687037,25962682735907564281265417603782270,212690515951490011878973037893922068096,25962722379007763540733579691071105,2703710616775713404783830341251,307098595055344753263908485,10385623761770341198625959405950599,244591987919657471765518364900140160648,244591987919657472651088220817162933897,40891873368057206489985558176896650,40242806545342526425350395924059787,2896563935017990779398043879188531699062412,2613538739745662274538548713157635013482125,307098004867629581708170895,307100366086913007689275024,307102727270154442511881873,307100366303112178082125458,307099775971259828217976467,307104498373784689021687444,307100366302975838640281237,307099775863050291858773654,307104498373648349579843223,307104498445846681106126488,307100366303098983942592153,307102727774482833986688666,307104498661913910103643803,307102727270141248372348572,307100366086899813549741725,307098004759534394558256798,307099480607159876518811297,307101842006574093455201954,307098004867633979754682019,307101841790401311341418149,4714380351523042100796253968038,4714380351965818014954951186087,4714346501600092891179362195112,307092691016236518150117033,307092691304484486487873194,36672854840491326939714692990801581,307096824095715345620670126,307100956238586188086515375,2613538739745701888620248441083411248322225,319035328422428814844518722590063597239,2765985240126282343222758769305511493244601,337644520363417635294140503757097932474,303084592264994792521082999766599997115,3005542694857550739783865175578043629311676,2700651025677343301486909396623889470461629,2700651025677343308737807983165050343265982,2700649695394632506616665006782822310352575,573444107586081785208238722358002367171868238924140146491203815109693537617854446778298471472780539958976,168831104307700759727837183830066075329,372204448045827342873087135775726114499,2765985240126282343220987881874435376289476,307072276311779123620624001679806043847,329669314657878817292039203427992344264,1640341950222525083348635941845752737496384433088239305,337644520363411592435929861687341356747,2613537409462743494864913507544896819828428,319035328382805062181045809542007756494,303084592264995999675852910796560799439,2613538739745701907964389990706762773567184,2482868980565172445908628572682811599099601,337644682622688423272246417401647568594,180786691213895330036846605238414874324,1481004571746467187767210688394810408146645,13202983128245516506623520665225158532456879831,36348613616830967416990247798216408,25962752089563983915312908680468185,1481004571746467196229691425695015607834330,4516285767311230720409042425563,21905774922697433659117078279460572,3288119873500074831258585700062,350923493198474048044319940170211464928,26936278024267008336379222115620577,24015403004543193477223899436586723,5031294213456947671858020259556,3169272794910591327533938546406,13462201165874805119458173988412908959428935806035683579623,23728934877907250036687133182407866278515840746,271180036964486969098570148354213025517,960911027232220818239393647272359377425656651473590001,171007021723901699623943275811711212730661265086194,7847263242607742227210763747446380634049648053007063193335,1481004569150229626816968326747570483336952,328339924254255804863683548356645459705,30830530399284353119635293014464250,29856974723800044570458016686970619,1481023845552534834158399017957915971819260,38944762046103104012139896580642557,11329572009737704457306077032904560444406618262126465521408,40242806535669791468611287131789057,244588336937369965121498335066463704834,168822178829178928835897505840500348675,1595543630771462623844256757371095052337394431509501700,244587769029901062874726464543427696389,354247699230681711719838945666519897862,180786690877116401986188154424785016583,22149282674138034837437044924684040,40891873363218994112033057020745481,25962722369331634455210688206870282,3179077174009660196687355942667,1644360053834124854685791491456983064057613,24015403003334267657609265698477840,329669152349084385622141144489129285395,960866084763298995719095220484887620528316991672522519,33103358707245695955364507380619032,40242766921588976751985115715245850,40242766921588977184368063338157851,1481023850745019897055898432343699773167388,337644520363417637064811762051101103902,12177148849113675749581782675576498405100328737,6670228798411354295501745248249089763760267745608138331938,90623896349364125225806625268993994627134919022371,6228819238102832830536411898198665575206750208203872376612,2373964665282911193225364101751031268513577,168829806045311986642802978378218903338,20609265639590651898085404767033131,20609265654098647177176492921984812,20609265654097761733460954863507245,20609265654098647285262883978876718,20609265660144014235084579724990255,20609265645636166547960479755933488,1436881192078430246597674869455072546332873485742151473,168829806045304732054867622475435775794,168832483491746767561028375376466155315,168832483372904524527501631934532294452,168832483432325647298643600667748734773,20609265654098499603223903245571894,168831104238376118413894083522633013047,2613538739745424582797893724418202455643961,196739779833645886687998519554444138298,421300192867143239636273261069893311123675598345844335442434430789,421300192867110314196592050333103498133928117184441593445550004044,168831104238376111624879770450149119822,16458891953818143569227199245614054489710499673,168830211743020449517901954486183040859,16815703876996580739945405455302284090326226783,1481023850745009956058883831352976476477280,4575714140242945341170748200801,168829806045311983838897879174367057767,1383053771122908542917751762244712368838505,2765985240126282314206768085022545616967530,4516266421989107466531909113707,196735561092470088985931060166139615084,30506011845625926320794541882054510,1370957968340419301928765431026847782021359477002213235,2221506862812799948659614123184756757927796,1137491850117456723100088906381688547413559901971453813,289791906470760073696248072816679327607,2786688623718897750590084598212096556398641615077896242883316568201657161835714430,30505982130228099601593102870288258,1125538961652482863715041526388488578508841352172967818,24097879605147198275681685072287631,26505038244037629411324948559545402427540708038050593918657091619359135635,307103908294107530012399509,760336734777601525342661610182426890337680450474514328,29856945022911246148009197032609690,40288013329350044784539,107069505615490646057029528997785546517995098511407721356564383,12132547385307178685761299984929150615064680353,37484250236870208234870812166035362,13069553010992042246355860416995210182237063697913593567142,2941563158437869562961677031337,20608710943309769645166087969216427,11419359170177009375143014542651196351712761773,2613538739745701888620248693388344474081198,30506011845625926320794537317668783,40891873363218994328232229829515184,1383058424394796122671637311369066266924978,1393965405687933247717782063706294398097332,170161792686515289028049539732460672950,2297891170954439507351533885369,2765985240126282349266649871514919418337210,168830211743020448927462028939401533372,20609265654098498594386786967001021,307095642855620262333781951,2765985240126282349267387741277867800401856,44715231907040337172417,3733735970368301969457898133443,168829156215831155805727893340061210568,2989209139297966947523619344821983505225674,28272977319961991589114307074619734990671857321378806119210029811502454743,11770332094437054147868456017805518726433886655574164543452,76337109779142162402440993379345275229807341523779196975978462,3451291182377774715384521132137327298433020302298490659656325955622885,1364971656964818781575837346117995088401741897852655592,1408614861751299135441800234891072903436644100866187758734617430916230903536210866508563460486536954721312182737200728000316511563970063484098559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 420219825276292262877677651463122818221114357442702432004188059757492556057516246302243683143271792461588446650684415658442209400803434401925499411279729799771682416252229504216455828360546060706695437076246679109635208298621593431908215673672154719320943733687398046067133129033084807120821046729376090109319059727575148707102351127519350492317780603752451365041743199271946157906628994309713030700075725619822805218710662620480039205654528172403676380839671732550004200566834351014167115578501401544095224075986803803273674394077150473145415402502713978112768017083654835819933800923607882054273386085239850290394488881294178759714681583674900544174476294476253792924622893158875573481302310988994993581669998850042461034778619121473830142350336634296177309958868682164243190802905943555724704049614680134336430667495459540403174509717924929685286642814108234928749878459543391989569345476105637648881540234001164024362718856218822723194624951185932513747747157968924687269640995099540969839230110504902655110114041365498048159888890825722236767282558234497640478104373608093497636793809401825233708395759915015643193818748288653350788370063834409104762971960173031089245496916982376482593299946048070091412987186750645306617288857308180522143484871564776744038639900293580696659749127112170163128432668555483111574571391612692926610341873886187002830284399213318892628698374501166387101767239699280372965976408114272465310687801552350801689141172543755169455873800268193777268218183684710444391796791033839241423229039544325340207259885871661388045889849225074602325748708359554537641457450739611853494633091004374801393655355913116061757993512214035675238598496001190676867078660348771933785410563583818381602260592362143388677859603850428170206889681644876772493599253446562606664085469924924449690350162439829586372689862856547099797093303417897249742598363374520971275848454671962443147408059324579379660288924330281780709534361227168510053187298105382144144408859979449374883092386876652575097857724583021064766099446220317058122497568585883802850752785031251135046187696866388517665183497579463969159476967116838669252580314514785636499896529404024015591729382113620954937577689972966690556762337703998272636295680291255381145425148575968452877963212168696173199996009478741419851151037318017526721985900289346647279931296833999111380609140961649887276070507535056551114255606584711655202012627452786823580487921125558351171240891213072123423450524005833720565585936669691464134991602424595711268435020877071755497049807026943065361364864823958520008923304323877365916689254245407762242651552467236356853147373847838437855295077993708382588882331330511749170351201442818561095770244429965490355744460176980836826506416339098925210773918798972191671994229618700969804210620614923939373299273236224822906190037397260725773976424377498444717710767081705343135490056509131968339251201964427391926937964706899982446945085283744813916036828466214178363781364392238104859656494666738956114391866999219031584256465080802537419720656647717649290361664746053889805328337859345616034309891013104403748702633935329452982573443408767041954258949121957250807362060448163631035080161805231620239196185727194943322223702895296395307965754565497558709622512242216291672716983301029527752544182583392544645036900549721187129489249726775424210030703110607970946510648014532597219996372692654232628332975317856318419090575464125462459336389799544990953613027508028062860166842395200838666577591474311449337440826839840987818548021669510729560341608400747910949768833252148334748614272478815859466448777354995692070348996813983622237648920141424716431832540426685899268152998572771903266188814639353541148490003697347181257692258223355166776875832431955168647515733495515029292668276493222282395072478368925188616065224013619419486644531727221088484903478113976474076341501057499290149541102360454771674479946590191257381115109988837541330270918438451108487328608499560500878593022471472164007527636964537286738788150061451022916168641715418966427330902882290632170689122)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38944762012251705233330202360158273,3765084768711628970870569519364054242009306774373868337513445317169816317273217146,319035490691580148381606974190956976265,1607519175187752042356017750890372275400455142766647441,33184537869307240984085191760746666,231612230420841123749709344342705025052066844727223319749797608360104908560571,20608176126606099576227859172464828,435153233314448558290918417631588347445070235747500394050349197391114397063387,272040336564219708759611626,38944762031595994212790944479877476,168822178997576253388018594741207210341,140912772126181487123359212096377624947,38944762012252443265240331392653739,2613537409462743491235183975158671791757753,38944454997077333360948881503820220,94419037147318265456660911216824030682192777993830735152880062,11329758657821794996389027224073115569451473346,2613537408164639574504195547822571764718036,96427612227549154236991361847963677331466527301957081278847446,8478221253775324537201126154089212200360366392172473372842959894338009494981435681304306417506775,2945653000388657905628427892052766211643864,11419364603395549204921783717987364442459478489,168830211743020448927570115330458425819,246084694667540952904499677078064166719682851509216449823636855892027046468064,243267140904537485878145013192873941473,108525685420838638269151120002340256069767909186019,1393965406417654333826173408162059180972517,45600675622578395650537,1383057094192898005207434021762363069700587,446104105512724192085252588,16414290442819995826457161944552381760980556269,36997254528935653899748888864332270,418001549987546144053803642193248090004522464979493292330479720946,26449361533613012557561542568155635,168828182640361930380721919294704228853,134831242885678234715287371766528706132179909974523,11419364614029373527758063242436348559315311101,170161792894489221531456007431384340990,170161792617179770184806340240045644287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 734346142510230396175325476920617477031011610623919182820379234124637507165955244193443768629380462509825499070978606322570476390098420228250401892340612847641306425279049177097193988526538020430945185287709631786602417015141087326609420310983265398207003148091907279199720145198101876286184515970105263944574880733644628535716210938324944345825413604037327398430070033388909665430487572416787803982083475844959656003356403270167435227302554016675803786010161487563930277541851371770129357118150638051477078387046627699809571234157839659386667104969553071272797932534404442622947020230046260692428598917474335464857660982259116127564531110767622701427013744355012010198092859007116478775364096824615751455527600386460488228501331640102340285432830006765490140585015043525161616301333420016347208596143533858036217635591709136886754103754239526225454256545106402480553030664350863236967146324686667600406834881645359343909604427014345512698079237422373405166195250615314883191596235419845367045355247481748676328574915513224864805211908149433911296435013441773840159956984312163963989331386420817490806774253928897985161457154201771935647751573502409811315028417478880254287809408124320532605596143364677863607424074858848487817565460154570264818830560232867820706208282825152645170102572440960631786763532490412141183633794650014079907957238100349538814149907352936906345225563218354200677199163042372283810417270247992896594217486694819676755577785626310118340903702273317551727640190770259271612064859398320833210931790023562791754330004691185656667308780931462134439600298682144951914607587643640605057715508931686121735078969791159414467758887572772818193724830988486918966548093610331929311886608543973697688671116321816517659134931730485199606213537341232973389072867596925481543609085192883348465235992277505656612981494220068408980164316985647114172092622508968353959715893219978549412443221013355981402462338989675548511855089593974468089839661495201897411754862851751373190099452284816045812244102359994037311448186005012460418973518184485691918937193113780964676159071060422535628691289669649664238154755757442412707679498369964647107390787978015530158124996158841379034091263067412345105661562420632504391066850644443564901391168618356773033878505908476880878145111912893793221145615153807690429348749749252232020457264913876910081664739437304593455375866306213862111675623350318594630921491133013707041084093012850954642102851030238004197452297387575287888689828897358148700272676376066552415388599208058969628836365332746111074453935302411976777797669183242590056419829347022838890891794461412330595338465834682472053663067098186129048457099185600849419684460738235533849429807301259779310748227070545878102874386474622058227225223269948198831066716289128218703447065550349736372201858230689003918772396453712672177758869189466874853902618757388272948036414331841174203626264808041123002163454235831913089486769227115851026144598539877991724052958067175459995779678420915450450184548420833520762733563602488513797500)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [886073374391272416028104420104935607410058051073907404,5709606073129982281463646862395991272282233587,24015403025095965572464711605721889,341258444614200906684619427034428554374291904668998543,1003475098084167229704507858758052831696434882627350305893049699468726253665016153263984030532991096822726,27199247034448747952145382443570050038644335424464048552380829440555759453070760123389,2613537408164550419850595836084732058541055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15462359721534177075833893578904372693056906563928768466433708298098643147132723118402035176412920998759472590111093627654772092015685517613577693490392733618691639944331287725518585811011277033252640930187373873516476441540677688102577430388762280107735761105348080222942179012658917202124045379247636211722831391658585192337209841910608457307125443839335025911711807430684044894593386925442441390221524358569996829857593440759160390392813609213916508507464665589318523527762212755751254427709620383713317565410736163432591729516897400674628623639237651731910337045363975179098555933872824002964318565423294627041474558704837553022428197320187117673143863372590704796114755234233875090422894204114562820870200469295142906132281151026265427523349027946254034905348983428297001494109165672304308363061441255171413820434107660924338364706879214011638512074983706199728728094139666857510269473395213467635270550781792745432010607981065213119732390549932680788310329989797785920985050169872531282593171730925519945544961901085784571871698581754916096514691837590036266684577112524690730385663915962386240603960798178442428047081389405208501430374861402864164332166627467145195393220799210085257636021892245961943853399132109117889076345673722795981572021073358726109071648056588524311302825919960452330468688089849211641522821674062475380427466272723369780705206567190006099315769540487063267967299505935797282019887960435639338793279147579633784480095738535370774307161846574890472347650335305463772354906801729786486133783953185680585035810035252915887567940060989446007956063940879720918879370771976564848355707611453114442277190547821150511056502356915179698157498381518553631278713365711934973005266326801880317949793689411938881027619415190197323736505855317132761320262703259418713674097133881808329907395838325987235581308744312316054559191410718271864965290129930402408757571402388423386396681963941219908769646030089786859900375637249050100157686708801585603701837088139504934552045974952404560113208449926642704868577922688297489475283447381427315447481280091525083950916931219868447180784880188212309963990223116553032379345436836201844307939648512251442371022138624281136353599707629684629939314403521718173297017853662594468744805001348380147983781878790697178476568682655104649873009343238344531763539927517400719467607840498567922414886993213419723938803305780829024509725795888181646829889779697226089689976922344946365800069343368943043693615155182075978850558607796507755917380845194780030142405141673625619737568271276104083681840058286973839124984009132613410718484168659916065454929358317731390753223478981483792264337628372203660937704689378697700016340955314277724963599711945264822163091801120223229325775733042758325954351748225930324236605421422298675891447519115240467780608989703172663735745964800213853242655380)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348544258338844324355649970379776,37970849813664483375029323817425932,271180037251692689122488069902327094285,4753999269073784573876480515092,877108568476969493647754422657584486532566195659043555256364538901,24442999791359063358147699123489772180125129751,310731423478581585656945688,38944762041267400769710189517478937,2439312836300831835596814919854911431515162,180786690887019920234345788377034660892,8478221253777267287619126325235154669953817434488097906924552456038251532073920156839095144913949,4991680133381109779898933353502,20607271629176389811005458094708251333117746207,2983764625646537625490406682335682154568736,108163253709872121097180694791625973284947055877154,108163253709872121097180715344840718336929064066083,1034939117892495671045059344981593286176802538106991378520869127726805381238163774327801093156,760346967831805200928658640661735120182241346591497253,22068687928595476779616567053294630,2700649696043699294270135209474886642048039,20874880581528697532775208168853780319121873961,40242806535670381890522439967317034,22068687843956943137421666868927533,7258416750035660559376935191198628066203885621645651582007,1643335103256201796808859129444935175675504619952675905,107677697782156332955455546982673157297491663838976164132887619,3479275619725654016804185228305548730739825732,11329900246524833540205588091759230184787057736,168828669596456981829368571593855605834,20609394405902195605414496171596875,343771901384999769299078515254575351654536973762744921686374300435644464340047,1377628529330326676726787055228661432884305,117294695086869232311560892440361669062061644160088,2482868979834995800283631306975425199479897,47371563053654512606320,696967412583814226732186496665067318254708,20608918983734374442753815608695934,517868495881438213166276301812862157326592196535753862,910074302550619694448389757556615451809809194238797721730008947885,311059554472671179879322269065293733041,23366871025121762678820335533169843,350926332983410195683655685715863608501,370207522650437814187655836135850777793,213350911039757357404988684168257969347,117293223237729333987093793414845947222209677335761,117293223019939310667490138593108784160217434791155,1383075706305931883941663034369009574878528,29856945022911246148011396324302226,1104537541719606767881145787784713431365877260693380508,319699942380678170810409314351883623839,8478221253777267206093351883160131662267189911082404381389805398327415543896194548043842863603135,2814898825899734948486219871248740990918080,25962128094038233149460105430834625,27748455931741265607048469626396098,108163253709872121097180705671958349816611776011730,69453588600573953168175793775282959945297066946638072120840518415760611119952312970622983752894225876,1685199085051895914015898220603048354278323534860921597487499572256216,69453588510943374105843105912758654786127149129206230560714055753104497533218519402738367333392293337,11330014615965239826388342536995014070739836379,1383064406326425298504048488006579453828573,379282792822928934904456514525743427120597676229167141990694175204888850230384275026957847266569848078333373695401471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4540117283692671095082772406133634344817701316301770276630802802521808573000570825145151419515552672935434703638542105221413799125809565848872036497175147772537889504535012629361637848111993598638015992148470397404498560068691006218538248393681760356765158108638272460526299961945542737098318478000049518017738933758223031955376146699392118890174988031555369909608440151959773839113519539556871815804433393285547270326377682229399411005468288948148904402928984371053097485132881595053193621511943731932223903835279281226611969605263726342032075105617861725404421960057023048620759957353778864550511079676053840921098116598190312153817690741888288762271218992566878137726237104501363286021606363987804231029474408574836179995100223232829545927273056029797064366674923440139903313246860864208818646885955366013340502010449775848735743208615506568427013195297361112002292831244321787919245868488523788715120734027573386428694320002781669565010590345725306050920804902460857385955159001188483418879884639082883067146503549100419072749756497501348220593356224782900969635022491669622439770462723023960557096427339054689096156974193041790686290784958100103272867721129664395747259824163641040070566925624567913402506283821018222561299064349118272334920915906451487163470766735636722745392357288833243293165671846194826740993317871856416618286438314683139010783658588937545726475318038610089011945362243652869929144707691039903358979317060069224930592870416167076227568173996289273023751127363717464477783096895683501278140100907971415351213517716630521425998528536801077542509340189864549640165441378925257592827434459117159688279226121965753240291829071870967119835054618380092767289602111410054659256090044017518468033985444221377061069632031049976080381416478381497846463466649922469922036509591879276021160670692061951217997660015982791868724275031344127838350520845962595237286511159559936820137788803435834695271146757219243315082129728455724048573752899603370536867418233389520400479521002725066072445072532123779497512840349644595613853786355392185795098664800936816224204856402176943949916968982848635990765016459697019343040735307304612075545415441295445047827853955338926756522794161699955738269927126931025220755686915201991891303051652325795280998694069639981116826217982011180450345002889071235581308354811126028742218444823476323837532472718263227365957310886775548467365784626525928500538061937846201667029216697657139640179996109858943668172077931915816525368805970160763015724314195359504551691050464136503054983603050172977838263077815712459494213804475433396951817598382774940463901149115965836208177907755333382030080585364881919228603395797566632343580773143304921768985372086139091122252615911831364762188426226087306766072501868073768445234959614358652263488879600203221798554792577038571070831887945408135455927239790808451700231003249079755625865656256025715107479147562562319589832651596668403311558318353717986176560806490705023541631396653888973222732991024889719397623705105243755218036812970747135309262357183375959971084478267158120223559535366513822447624251769245066)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69127888258815198368348548475975212645,2052663663998853135124851237197812475207273,30505942510100884899528681235127976,20609315177740862779378760917065455,11196324492944136846192579546031983454449639254,15421727930723020993823769195385889895434873004180710590546565992971246029623195508572,34015796365306567963350483925726583999764839347392801381504131124391157610,2248360270018290800717692247917,26449272401930183902095367632691054,20608968437255940721986828655665008,33103031852386599208192030580416370,1034939117892732830432699708830694180520283417838904629858248451033012820357644227155748560756,6228702484215516477218560854094753202577968806311088824182,168822179037201213796971707679280242551,310731423478434250561691512,1592496034482283719337219415779863742901096435256729467,205712778838913311648423129355998101982504283548446366685403914108,20608968437255940433721263836372926,28558900518836120690602156321939391,11630828274860332546878950259497485034033664344050548582759033733434800887666049099220868802951015904782638174536345245270175444151410632,11230887677376134762421853788768047281103822289040644120521,3464771149885880880735926176730668918611564566586808314574422627426276,1034939117892554956594748850873650154521126986315812252753017935695593583521175825850176741349,28640545140307069604022170619486184,136925088099204199456487437825173626858,175070286481319985332430195551315477043733672296162790186777303037804737051940164215087103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23504104237033386593376216943198550742490861546958747070457871539240464354166406260254440588358303637966348940715934237481275135742879737526272883247063160082467545998928484235943372027947610367445544059303337104068716592830099732586037247027183148158493081450824062927642391562408749430139214656116341901782680164779442353886784339048964247545777439733781869152870172181378793987514083375693439027455831753377420380580225721578551793882360013490959874493781113282875099445210424993551535100066384457322660269818615987673716521036917031426914416598724069654138043535354658430069913691513746261429839561739333969067539189094642424578520991224281696126461714698173928206168364925924951705652970809847130372799683938829501346197185910415373608247487756598400969112566408150864915889014563522078620243960379590548202036769452106647845480086834845642133320862900904181416608017647574552931742436893091363796843410286687941295917368455472404023561115328456957705924447532423327204083963280326942498444447776964986217537714344677967920501035415965291059101563504134272489026123923739649370236445643320182206393859957864599434508020041070759763488081727283263497397502386793969662203712103419454699852051498582647222600389342824687783504538495846096120586537309444298710603044314094457522603820450284548147255976696850890902539047070656023075693592979004360870339214009194298547581954233311607121653219735136375959729565488122872081232291911311785798563228211276290605857389139531178316461253255462138062972854671324073535664557628835142210794259765795073961427173824784465655778099214244166499865919528738161697258049967483853884435080099673305692047953487477650215957395942454109989232434439801259547312971971767295846381132190267649127403257495572766128725294267545149108284470118123260130724818954230830348719173288157183005015079774873745149342980021755217496849945956521610191494945792571778008579279285057499627087443497218297668987815383442456532730305823662176417399474559277062237392841974781949119570498227209081413613556260064129773653262341166985121147103262818381205725848984438495981132019427087247981353922402486514292376200664956168384267361437385580350641895517193041646534893561407022887444183753336536153679659634094761974492865951700886406711660165901239635940153469349612786147364959413395911574308266581354544025963450240787090849845293361702354544501502522302818237101239431614931408188236194504093792790169339703009511954013315890576308498524521106276642303648938175014555138426361187173679882298047158233110371185643324861241137205219523796891926978415819439201411403045100490450391927154922111894846690954440957051335742277074121092484236286786615445631919108977160298369445852370202256528550602490279513074238228930177545193756734589995867412283900661105710522383684285408704256418243018691821235036357906156244852004479323848778369242677999684559760554067598510872702659557822527721571724)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [18174940631905824673532203854995471,9991855547243014801843809818836520096911859762,5051623171189538904929498649243513796965968421438078689333,835967140690066842693339587155652469989094301820772304196784431364,310731423982984743922180437,15745268107465163945610707646364434383354569064,3424262115077180367990177712586457582953575378628555336865202693054850,481302396516819045907902639087079479702091126893981607707689830060307875045764,38182514079272366577532242260528826487274930842375049758692570600651115219789061498855884145000786647864710373796,353584464723875827563219733036420637094,38182514079272366577532242260528804244337626317043084398416614158073089929939182104898021379314283313476711588343,216635810912292603107156367269949664497345808946451271999179140629393568721436462882583197018334886172554826283904498289443185151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15949480310031639231877304069537147965578027608675723696959164941449294884201258378470280199393753199284325629709019422140103929990397995420693289503556127522879615915466568161531416624651424725428024457133539523758767066291261223232240144480921811959882848159229075133707195964454290460507207345673648873704690775905482528297522914174920139279913488957067552899672075366995012511945652662750858387700294211276791671855281367021411742464205950572220456973251677457418765635011005413888313604387881146711389781491429131275540484502614912508311204761999051954382033867153402449191078248103814948035239658971551362111763002598037647064627912537462342513750342012379282728637002307459394355885770222409970610807938672646135967312475668685389955624746634054104077367598865970830337164055697865087491778963985002499671167334249840983640511001668191824322670113639070531250546313148063609125876901007451200812353277296131370382690834094582851457556023060503940199735557383250450520430283483527610545685930739900113296853343929775249697111134661708717020128823576389823152821161302114808429268231537723717455961042313782854827018505732085887369631727819179339573354276516085446204120392866871290634653916636060360401466211408037703480956902328120404256188505500959753916457982344788809361213870400212148960569250558857390796826371826423837872754744046574755800306390949072712509798208196864136558097301699561609901618479271475266423692321329631918341307628197749474553443932286162910947062542760412295868917563320465376110789542699874671261946412328885439916443380065512326069825588582381833905447639226082604388797042927392618562479735363945763781811548283589592330517697922936078047317363257445956276869998526064739760375075903530256395821104721471903056723861895146793415343971279663260869154286800460952683239923604028004000881180745403950438206523170454433350521430873031644118130171160990449659948092154338545201101488281502159144986982907560375081608468154907408241498125562604884020237266598864738859972334285715815324899310376486891648189414946292876957247633820290257398005428264546105770310915602415726138555164926884082646111681460758809462974791286246722341983202433577143797436304578966073462095539235964483433266984911238751765816645754720221900160874448795616329369001025719132919836730282765688560857903757018687445819182473701654290654962756193676020148405716400930780266765132851257723955892184008370200527043509353753416430261153044713157818542603151642945473972166193942911698839481259273192040792707629445800354567254375675110668522225326581162969816733491501205561598277572177001774810080119257479074595054221493226046614861342666184027089559738633817851792245508042196386545645683901635265724797598060325789225166400820009939895972067497744137366816069066255150208266105435697584297721)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20608829787971539804516355685753402,2700649696368217847928561936258042662625879,212690515951475500046591039888205816491,4242378718261098697737455650577043979572700360969132548780,1922010519276003447298290273550874313859792,5620392201970728390627142632929494509331522259,30506011840787713996911619163333332,69453588510936908903769778687073229440951954145339854930998361175207906015013620348204234710389465818,2515536087545946021851251794407561770705627,12177252340817508617384373940791677836912239325,15577920661409089415911617509565151,107066489577450831630405440836474270603173593462468647604822753,19797880099580583540143125543133923,2515536087789612259843421751236508187501285,337644682632602820524849223268886258406,69453588510931437194642909175411229626783820405434620359769584143104904220905007531211725653726569191,136647975656,307104349142302925968679657,15745447795833896615122596949985650812838322923,18418537597247869988723923753771758,20609424076561650341240891413373712,362235156759580766863855809095406330648,2700649696368217878152888342503662612259611,69453655358316968144811332472019271016827889522928168314624322266554498988043750774316772825390752690,4526201378212145744371182019508,3654448564585684184679862870967,568964071288992016604238326467668272880751662678174029462967145720140325388355000239659181498435683591096,13045727517036897589228899271357857239691079812534991135675,69453588510931437801793645095523219040123677821984057420162666866901820559195555354670266629293712317,1034923700204537599265466578880845564563869625395497683428217007428855418461988215546333144005,171958756179489598990463616137633394841410720577058470697759294357465493862733934044674408756664204654568478496593434764367733705,94535326036262944203160159661118690252345336791251934385120248258615327453804262975780000764822341911213462681590144659064476680834995299327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 949577877876491422265474715847897716456691335302065862856669854418815981067160529026611888539894222756462465045529732027341757082400667119941111372500418430021932086863209355036230291928691365170375574025678531066856793327270494567965130864725867189216671646213221918092996957327168200295689731341481194074485000520422143246288630037282438029711019207400536693296022242942918689443166488105355169833440537482026669055254576936694109840891526093338372325623997960747580257420860389162639147570536082915171985452516063655799225014390328069746045621916447275921477937685352332378335274164000394259713921518062630628797227488857614728231032273378416525800142127292072579198732244847842151422065295886978910024619751217183865768000181877810942153847584943706802318010684045231747680626320893502815547053646912933363058653824735197425647862492404073886489059336543283508644326156012479205126708411238945827723098448201103081480618646835659980866281231059586352217375132676526069832554051587548947557306703443660899625295331880577172214140317345630141810654673591694357827703179578655369511722426018486693043847418379374990297443737167844376557578236784617856209946310845650883769562550839993818931317140818290774993302361106511434000203322588853523653840676557534561933215509735683366006065968403384743673130782859492759030916107091496682554449537000001465171299269335297062048761032869237941019637176914344356260405399113664346179725291078903535559826366727528459342052040072623358087935271099560091960997657636695094928610647653005689131258120863201485764733876980514214190926858653463907336749687140936591895981417249613300226496457805921437467215651286624781155831353094024150881416436182925891859902955585512092387752944150802480188393924073082378340871818536065712002245674877258715099183229566264924558481493460494325635751808333088306565877687469364207794071260528060070667979278084957281597751074985770454037670029340461924094625789846855325869257214262593966913962813418391414513781378597737155011293931086957483412463415536061646873201508806833954045502694166956729497185571981078639839997859259511263213532505585264410044278555462114185831673675392516313439261936545319489258419022918026552728471657586146586029343375094930071048499314286332858884107644537199777175115306323958118590928865873253361725429733487265376482557909778784333056631731222238926773035545967958704152092088297817462832058698201425210402704816318556203093293703843353827557373337070947118791945538753619758672960469415227060528872975706613578705680518218353424610320825828489483304748094267907534217746593569499041591289539553738789521563462751121377860526808451041500007996037451922979583144647839134809776780910187379565444528771568320182201802209066423853271227348636150057563060080221082106580581922262208249356030538202358425318074095403402313613488119115915238815345191308964320134828434991461525953196919907785881590491023815588021410618511329596)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28558900518836120600516957018039409,25111423198109535113332885581654124277511383157483258131883126,8478221253775810204424183248951566116550759326835280805635935563613485646780534478823563691402591,1034939117892732823195694131498431966547096854795910389028874409430477567891545226661177959779,2416733410593332912086616515940,2248356640289046589891889735013,552514816676287322310944102,446099678294150901181556071,2297891170954313393351990289768,4437068485128946540528741950825,1486468365370321746775119793369729260954986,1034939117892732813243817368549820759554100330942676316087621106487260284178443956056288765291,319035328422419143438232021534308181357,29856974723800044570442618154558830,30830530399284352705286530546443631,4991675295168948019971099370864,4753999269073694484289868014961,25962128094038233131441308874843507,2983764622968566329520863999512280167753076,25962752089563983933305315077924213,25962722379003040994113323095041398,23773307682602680281098817367513705334549095801,1481023850745505210664221135494759848355194,886037200932087470627067274175925021106451420717098363,168167545084268393155125295984755385724,10794834846150292915297037800674564365531325821,13203522181380874157370691610346478247218816382,2439312836300831835596667345902321755104640,12848960464113831284714535611809212740503681601742701700481,1592550110132024382740481360176909799977499658362660227,413046755310814839438456815484394333870361783832884797891529516420,5278679097571677947133996213637,250569294921735001846295281856107619718,92816550196992658357762614923343839204789440161159,4415972265571236923769334239126186433024468360,16227829309955263880487703503971725,91720290229864815675193480636901184932029127730598,69453588510933923810824958108622006538024554509635122640523570889002860517606510629667727152146130346,24738447346478643344174451611165542201206844843948604989727238615589823958,568963797081472921654776328505053651815944541547816867355044620435790010780115209702115387494666990626283,21204497049705088113759716947835005973874634500332996183162241761820124671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 65042848374218277374688432771519864937615566549182075110494583290107664312468674365330859607434349141459245086519867437698499163257470187070204863485900479541047770091314348893732598047282495967190092587255773706747546777521773760648682278713491720111544628858980832245277320456857894415529338867700862214810876100889570105190934631423816654092571652977244872920086139707989956730529734887434371487968892578605418101597206592219238731650579811965060443086899052984679413847594925229978850058213274343862855278691287572775628473292442329257800214681370503785392493319691950744572409672437033175569083010928300034515074114039625176090570322919963780354251008283698426724650680918983495415120708260065331064709326972235692616220028902195957346055276784211338648493574728567253454236994440438540085918966737870113152055152826319019538338742137603709692161974636996625283711924388193836127046778035818973180567014365705140225453373527859360956326731121432351799595846937942584600981027337696167553752840250583621043510036538824638431343671273482961512378619081061619352208177034778936383624310445728949209056038076332801320055921170377705637348107750683443522446514880970027112558089281463934752957480755827433640047133075333017437708555519011867653732971900983761540299777598311032792324843876824116633779867984284626332660853984679702305515013822990902443577865245500855790767170595382873474066291135365486879959947791619353910501908101242156476898933331709437387753858638199030259425681255340243200773760523547855536811632785185268960869341654724163521552854968153008315546353959740453158218077138960918834012986639531717594759188218087660236593305303689105982481089297343752007895820122727671396398898359313267204752093585300954234664929366539748752260330077024332557640747257824670670294291317270189325745498575398014728613166504944383364944030096294356753971968585261804420278329829587944405625298244211858089278413601685619709860023231493987509013448263278230748846058333462831071144525240470880937944772865748270483983672954352192649036413111413233622697230372054451544469945233117009872748659714282722893178882485987975839864131580661866405187744142207819122172658549924345590539119080071815634384000918082557342018280298459349289489889739109232345387559532260765313072993130709418948761469548446226200406565925998529416134016837699701124615779737322105958861729085204634739177078786522334245941656548806004437269836513516923550932111033854316875724126246645630589507005660710525399082109492367755414358783753901985156273938699391895003814340848143938727327349122828002537362125296236368598811548196961090851917221522524281532396308400955845478938902347860713292557770265379710391992949732974611666755033442447030998531444912614206263406241870611691368582402119982449806173645892923563723667230859080742892720115586623280944600108113937277275240561138106752324207398141415202995233797896088505414768528687657430024013080271608953874356755039893284746051549288394578808719029911306231513060842543948)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1034939117892414145271279864582636313236334065271695219193081343899779395156663972700253955611,271180036964453118732862843232924771868,4421878881678366561323924319519521187417616180005024030492448103081502,11419359161535729140109969975728502133705287200,348930787247542048227791371861170955809,426761587546799704031471140,26936109663212002033449241367946789,204715715834671364975213941032007902758,29937599234316129165530361137047079,220665883629064880959728941110247466537,350926333013140101358080030046031259178,980554908393378670689491461677,319035490404372014490852825457639433774,82218968219229460580328753888158462485672856659505,2874788522477691342063081152862347763983922,26936109643867417779956117622105652,140913745681813451726148126357649237558,8762912169371864912962428359255608,92810974248347523759699649386025763366454081726012,886037199906253190166647815972292486221687063608141382,3763488853012987520906568312392,3723869933543855745955119408714,13045727514478422203016165872139997323583523030909687244363,168829156215831155805727833967507711565,8032388858218151860399957738628687,343613469487408930241038062815040087634,36541956938209240966662420811063165305217582474835,121319088017330268441941222807873188454673724581460,1069699889406013868998261843543,11329992833241945787864406443752662893932258904,58751817031893593354826244459870885736679042632264784000342768531195111002,4753995642296361760984998618715,3723869935167475473622320817758,15701532284777997408693951039669331935401223776,26936278010966315509361283783075425,220660610242190475263288186011679860327,128626952476901354772030750437581408821114139190888,134831242798593198850035110392935510854925107668592,26286993318060046824709805784016497,22392612131991309025996220290672242,36347989618887069809970804823991925,218003209025043253752044588361413338742,20892646864586795759316194190902671780450075600534528195667578,8478229401918015425443471860850245522204954221147235527432107644739314037203325353810654583170849,196734181541972067974628985725641664290,3169277634155644667994081371941,372204042496676520563914927684375881510,22068687872975442687037827812206377,41657524960963959850114272443703956408225908238122,1383075706873869063407804656958639217977135,177735384003760520365056612203318711447033788479850412985051883316,1383067725501845458620695135210740580263735,11196291815866810011968004041531986138970040120,3288099321908715335158465963834,43162116570670403235581058788665151,29694695637511465467960855973275456,29694695637511465467954251117864769,108163253709872121097190597103014436712517074167620,166625995613806476520009960190630100137470623000393,25962722369331634527283676212897610,4912451969686253803995791796043,4991680133381271876496947717964,3032765284211196106300435016936745108186958,121319087369427323371008308165183199401885728614227,3307908780684068553995091126102,204715715527662235232439632857025095511,38944762046103104012137697557391195,3169243775968500050368572729182,3023792836591350264611886525398453966930501513007939237402475092581020131933300577,333656836316633305817552518644018423650,2373975297808347677849115158994580443408228,4753999269073784576075235338085,36348613582981044305651044321109862,2221504870350406302625161279719902338656104,24015403058946036005554925626206057,7401255761236838669217709631937540085706344043218784809294431405909870,22068687851214777970012095779481456,28558900523671824005096066573969268,3248480404210452950499029428086,26936753373896624423361109497653112,26936753373896624423361113792882554,1484780446829603364548063131018593270908791478887556988,134470283023916752339606839867814281903061489428352,22068687848796336359231651895093121,180786691213871154472293705198686742402,25963197756447100751516811624720261,332938478445526740800077446717498416771952582176055690476003675708863262336907,175401428183101427229613827673078337083423846737808,24015016766041863045010915011602321,26611551472500956498200073198610323,36348613611995264102502930590771092,289791906708468739755433353964437284762,4991675297235109457012913383324,353584464723875827563219691251489122205,220665883688493256400344882080453666718,29856826167367962137818615896123295,121319354978374359577964099074269142554329829451681,26937228768260037665020416604120994,9078979841781760264324113531085179123374730554081045967494119914344944698719058956482922108004260,329669314529122172874451501947819567015,1017773673175377739047863996742212563636357887804188586,140320571218324472271212354646464597583887350671275,180786691055414826935007816193742940077,271180767448148981525418415401665832879,271180767418438420582623332003373393840,180786690857339584946068480707029903281,22068687892321207279888501615798195,36348613544294089822331009730652085,1034939117892495671045059344981593286176802538107392819159026280260299548079804228911811897270,180786691055417248476049887996368332727,329669314529122175530890734953051891640,26936258217225494326579274665306042,200727544703063131495139386151300016060,13437681243433180350037854417710263952633941105747769567170,29856826164950110480574959574230979,40891873368057206435948964282640325,896908659154092586068223442862670747503873595565317661039888312263,180786690887019920381739585985157638088,3268310416200443119517873317834,180786690857339584503274565343962736587,1481004571746754405575902668784075293337549,3486156429272598746064541984719,40242766921589124326005875112585169,168166895938199380744525814365227362261,36997581385003233888797828038535127,25962682735907564281258820534020056,30506011840787714267134194681096153,93547390294867470473851696932787633774436465387482,2700649695394573048016898254708855166871515,310731423766811961808791516,24989711405599531839307121832536030,353595011656118440685056017081438382047,3288098111949878052395382515682,168822178918348088364852939138190682084,289791906470745565996116862691509184487,20608176126606247060095259744937960,20608176068576627000864955311597545,20608176126606247060095260282726378,168825992140099338964572189810940454891,20608176126605066342367155697493996,20608176067368439159115060080814061,168822178918348088364852939137652893678,1382991289699107560438237596411431503046639,168822178997576250436449470955131250672,904025729798185958063195223920243997257251875310544881,168822178829158376949426142149308721138,1382991289699107596706012365003089274611699,814231069155815901352961250545808093145588456459872244,168822178829157167728476636739290736629,9024147975687509413915300987516017052277363246019784517622,14273859949587372981579964988536977922396039159,14273859949587210504378539278098041940365813752,168822178829169257281802673811880159225,20608176126606099576227859172468730,20608176126607575315749356815263739,20608176126606099576227859172468732,168822178997576250731579361735975512061,168822178997576253388018594741207214078,20608176126606099486142670068525055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4752930615552405945432827728685215206007686264925963288843467201025292642524695029454940478199394211498279998918890113577404229336947521853938871643724579057091398619838655629655294511372135819194493799153548864650079449387006144040223077597450546663008283682128933091504967357025861301581700534314560584537244716497013403968194295716639583622012498232827582708782674159475283079672876791010574623770679609329366914850539211612797433834031231500696229870175781849434763969536170885566517631188186297049505475794568126685939284468771207154954637250362308543445188717183094067810701912772079650559544137803760232626007492872313859712225862263022464564496180346111887445027718313641621924636848970457880654656319001403687885151159469227582654508008705597899495260926732137004811359533576741430038148104529466425314503236754281464759010107686915436704752066866064231984822111741471345526890688106906763116881346656777359565987291221479309099339028774492097545993898586095744251012503342273991379160657490396766769979928310105610035384310070785711993459919152177460818405643560275549968727821678155625634935939491312680898549142416371557212730763890643985151020288570382611334008340788400573418285533975376134179932819315287067842644075658149860927883951672729998800252350811616252411561419134606916812733690577203893148233147881246364503817840267068509027918539534468147082317150166402862265980434261607566531784056567606421904367676205941101137494022681111924430806770581541056373057033959647676482046112413021691721864153458820113869069363182672947468464099548416330623851768651485735751203181436861268869273284156372567236344602130113859252726104875120172644943795909396101697388694461598573375272446842271016407909662775832201347657513073982163167846651428471359450863786980642455723141389130177497455544304719714755285474118532554506715882383819493159784178063856478044392152539150843509262495726800213545995281141945806381261309692972260873562889426695776001089972418996509505323557888408792475805702405498425287588948591908764496259938148151026775704940596313299490906623618670724020560621022412498349873411920269081468351628307540604838596515957670932723768050415378663367264360241170854185470022090383740496351588632241227207290081778571617355874255378460370864543237014990271330433261892742920388190915033473285849045229504556128011906155063338296609562333274574352772561742957769336833443144675058002359267112376929028078475356316720851271118765088035528592958560686566250593341828636623488653643958945066759820625399638216794740284171787484232606958039826472505700321943397578490809015282508913809743617815177006381187070578107367394614069094806552855226528292845320756316422653124332440885982278499362001976955477635026608170506861091433036439260456981180517689195328355614079810478189296357465722172967097464496316623032101486299127813609352523085508843770166518366445345042674645693667483145089422249799701613160194142961624188465901765704980537236360412892552365817694227821830448015628008581662910747710098469466131835342592095880622375073005075867296477170324356766167127535654904311769465451025435156909532873192970198677414667373553775673904790174083068567167655955483353757217117262857115934587916722465444645114983933934512308771450377379363223287735811794193422468054368438421334025126603432394890134980968752301261618590726063069349686597000404556546873096769070980102142575633227318017245556141801899903389406887654766989867830778603997084682260742818906501807852751981)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [168822178829169257429340588807640197122,168825992140099338816998237217774348291,168822178997576249255731729652649601028,168822178829158375473578510065982810117,168822178997576257815273207825588955142,20608176067368439123077460526344199,1383022527611693783589144779285969972242440,20608176126605804284194292234758153,168822178829178928835897505841037223946,168822178829178928688323553250823940107,168822178997576250731687452526152820748,168822178829178930164063079147588331533,168822178829178930164207203133099124751,168822178997576250731579361735975512080,1382991290348144667756419215551050631653393,1382991290348144667754943512062748321687570,1383022527611693783589144779285969972537363,6228579746574764506594048945179121561639011602423844284436,99393441059059558270625151446919935453987124848661,814231069155815901352961240662840993607598239275067414,168822178829158375916372436424165861400,1382991288968594169733932209988307823732762,20608176126606247060095259744938011,168822178829212778758900767450355476508,168822178442919874585940223439740872733,814231069155815901352961250544599167325973827285166110,29856974723799453842295491314362400,200727545039799747142237425732306905122,40891804034951788063798386862336035,993848156205877428237341806108847068824440280237320231,307095643360067401065310248,3644632099622890358545768163369,26286993318060046824709813300209706,1383022527611693841618912466514262928664619,337644520323760029755662765191688759340,20608562403803387331542174464780335,307100366303098983944169521,19447632862235581270642834838750124726285903922,307102727774482833988266035,2700649696043699331752591019693786949101623,7552898352620020765007777255238669653502259138133967022137,417992910684645704202406109637721065956942523321244246272074950717,168832483650209137956524886657809655870,168822178829215196610521982310196324416,14273859949587210504417226380209355557916944450,5268825148234468381264084150339,3169277632975053031883506985029,134472424053346829530912235396271729664673727686729,289792230989302851790688416096840198219,30505942508891959097928450569906252,310731423910927149884647501,4753990806593047253876044769362,11330123517623202208156931598945993977303738453,2613537410111780591293612444441585731905625,21696115886713367581569410883856090192613504910596813965338759,980516218044207988565208049800,26936278030309866492907713909139594,236968727547448260767086522288694781277651896773849593785499101331,1595404420911704179633527630281171876694242875129571492,8478225339785888508471895163830017843756012346004234587331588174237157036838848757807060493641895,40242836246231619959596417774168232,168822178918348090873808300343191316650,28234342320872701009443107065669813,2765985240126193174057769307307064041023670,168830211693496802726498384847711905975,310731423478581585657079992,307102136325647616044312763,23773182456033116066365503449166288686353066173,2765983910492469977372519177191936145369278,334986064332213172322938486457334900927,319035328303557555524547226686250690752,307103908510236331661469889,307100366302907668382492866,307099775862982121600985283,2052652364263131703673407469817862817949893,1383022527611693784799251190521314410735815,3723874771756197669667310643400,760324675292698258197225577179041775374820550073493705,1069691426925276478632840243404,1366734840804053956537292051786639048026317,204715716399246984997026656185748170958,289791906470745566143690815281185597647,4753995642296253656997729052880,11329464629925234794331211850185091446995003601,4460688102808745235149595802857950492928092371,181247613138379316961433487673020405765277484493013,107068475778495224133682119729212741186423972106151339510311127,16414829470692962932079703848725884702164265182,2648463604698016819374578202661668431648409930377264736479,110282352028676482365039390213537206240866393249881081021638880,7171852665026073377638547876384691034802337463061970118962552779155681,9024094069293735526481510091732037918965624578129332021476,2765985240126242700120788442152336494045413,168822178829178928688467677236334995686,22068856289640741796490969813887207,8656052683305351138320022340064064946265499619441110001900,1383022527611693805351137878075387687446765,337644520323774535094610709665668278510,2009122807885328968553080573473824027289841,1056647056067547746376955852058601678010925245440043250,307103908510306700405647603,180786690877151461277913023620504070389,310731423911032703000914166,30830530399283614961624373072931063,26936278010966315509361283783239928,334986064332213170994989147505012123897,310731423766882330552969466,121319355060043456867103959883122723962839407634683,204715715527669489230079178401102571772,170161792300235685547916077430778276093,20771703161649864030567636884465918,170161792854836449482557498496041036032,170161792300224804034947925058045028610,20609394425247961351347231468235011,20771703161649864030550038524406020,168832159131669985459312146887133309189,20609315177742633811028386988894470,168831509936067656622810563159638616327,168832158973174973033452199710103120136,168830211544929491198159831407215388937,168827615366786036211611548270871914762,170161792617151961939764485713530136843,170161792854836450515575138034594556172,170161792300228430812406762348499380493,20609434039329218483498430685456654,168832483729413120331137568951964215567,168832158973174973033452199708224071952,2700649696043699324495494327143859666954513,168831104228478643762339287539533621522,219335195448358231547054783704747583763,1383022527611693805352466043648694775163156,1511636269631083233860247126940818843490113893114194201,329669152269845343808517943360749447450,168832159131631298061980874897191020827,40891873363218994112033059436669212,4912447133983029388669789579549,289791906777763158809924283651164088606,831030827713656390964601082936944334361472898205637903711682177312,43567457720965612307584063237171490,200722352237837496736763782364832147747,1382991290348144682265743236746559136835878,29856905399157844589162622336018727,310731422901973498257746218,402582038136814802204469549,3424197927944522492453304121458891713368152383069913228639046899706211,1382991289699107591870308906391789776251237,1069676919372557115727129192806,106067228877151385419309299435674035805658289848732960367651176,180786691213871151963032048638804371817,307095052920141854283802986,319035328145097603719424473507422939499,307103317637965220652394860,28051636138076420437095264610272014668275350049530298391172692512487123325,168832483650184956488653586268501780862,11330145279740460148913507429269400848244353407,417992911395759559240557844427706043238214637335753960055888193921,6228813244119153518723571763990166960690552828405149968770,348265605361961126402360251552511633796,220660610143140764863012393888818538885,20608176079459025755046030674504070,168825992159932977289641647120147556743,310731423910997518628825480,307103317926195596804106633,307103318178397175936854410,20608176126610970003109259564558731,20608176126610970003109259027687820,307100366303112178083703181,307099775971259828219554190,307100366302975838641858959,307099775863050291860351376,307099774854175805069994385,337644682632591943587376195696091605394,4714342874379803979978128140691,4714346501600092768025738389908,307103318178467544681032085,307104203621991767179372950,20608176126610970003109259566524823,20608176126609789285381154980243864,20608176126610969877001872391547289,20608176079457992611257321358633370,20608195960244572039478378723551643,168822179037181870983875890210017388956,168822341306391234731265148075151632797,337644520244546377302857073484476852638,168822178829197067003412881494683953567,8337787521634645308973926931391182672990424298229921819040,356253711046496156823147070469241383329,353595255054926325077339456348680694178,3424326295380596937327513257248379833487334138752401434871105872341411,356918325044291887705864444377319975332,351601413061152224214249216136198597029,348942957069582392468441602015637907878,354259869052722055960056830256759286183,343626045086442728976826373774516529576,346284501078012560722633987895077218729,168822178997576255159338432947760146858,8141604147157149706634442788975014735214392130726978202027,20608176126610822519241858456267180,24978217690749282104798729103309200132855966125,814231069155815902683974266763498901458853090625530286,2765985240126193188564879142682614137498031,6228813206115516428318190507457458707338423374938097658288,13143442065967976020236445921466012287449149139066489809329,168822341306323533999850955709540116914,2765985240126242719469357084355943376759219,307104202613185450648381876,20608176079459025628921049973270965,22658951087114342696417313383865929538234886582,168832158656251441906094482933015259575,7400923368713731614709378783175899446572966125968778487310688718825912,20608176126610527281251490535319993,1595444614258633489215989104314499329954851943419587002,2902096847279968426410979438385129897175483,168822178829197067003466924690212301244,1383022527611693795679583603090576538347965,20608176152003281885196365321382334,34015230206426757539109921583113947483507799857838766892163940033660823999,20608176152003281885174373477788096,168829724915679613270423971034602809793,2896652329410025795392390758504330125453762,168822341306396070434471527001673476547,20608195960244571913355597045574084,334986064332230093742854463468311816645,168822178442924711617564414644201728454,760307501042577265465805431066695649136739364051724743,2880318775797028364749323463509496731642312,20608176118145094614493343409154505,20608176151999740110312221243648458,814231069155815901351014069910098174207564380149164491,2744207168643302652971407535167454341638604,168822178442925920395665954895064508877,168822178997576255454522366930574682574,2700649695394573077032298553212824421542351,3424326273684358432994770837846557106350350461489017187192628893034960,1652315302430970900228432941470400241123204817993214417,13535766957514513614671322656525515148651715248865958308306,20608176147164036831871297804347859,2744207168643302652970964867352880840845780,319035328303557555082564034023439346133,1640341950043966656650088179413178381878480335171627478,22658951087113774709644077736346303228622547415,2700649695394573077033331588895350665914840,11330134402671097382028905827745991366681700825,92810974297361477849917432359441111885541865007578,168822178442925920395665954897480657371,34015230206426759133054960487677338142462407864930653834822494993751583196,1383022527611862194212028526121580370078173,2613538739745424575543157350299834286746078,168822179037210885203528626911700855263,168822341306391234731265126083308038624,310731422901973498258270689,20608829785553541690190824626727394,56100818633011895472536617393752371949577547802637372207594875660151957987,2896652329410025792974539155303876848069092,11230887676644313469867272234049478984669986506236760566245,766340586314064610730206471066455529685454954794985958,337644682632554458769553936689547061735,13045362351352871332846584870446295671272514674559022082536,2765985240126113960406054371378305211181545,760307501042462914639459527770323053570053829772290538,447628265661634998533845248301756941124494708370143591456022211051,126333884137720325976779845992150422377062333246638914222861867634327556720217114961619436,2613538739745424575543009776347244610333165,1383074375049546552006281293523749727250926,334986064332224049113540155967673346543,417983469899142690917182318765521688584947288761849536179060451824,20608176152003281885211757947169265,20608176118145094740594132438526450,92810974183005333942904753695566376666061112191475,168822178829197066265579147349763271156,332930306953100022435680286525493626439483996199429579705730131982726528608757,2896652329410025792974539155303868258134518,175401428183083481921464366653289968014589962922487,20608176126610822429156669351275000,168822178997567789726815772409139833337,168822179037210889926075247168296888826,2613538739745424579170968673429205325064699,168822341306391234731247133676910586364,1382991290348144682265743164677979109894653,2858540704314405215737724545984237741910526,766340586314064612726401372820330381688394762198591999]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 472820543419782667770813283193893675399445751751053105538907633872039347431204725425701194900464875749092192339862276103888604452005605925257391258917362723380621128550186421155568730375731359330453408876102941379876494175602769239890563582065121828651317743388919768715124614662911790738363900075209812891620143447069369997208586561268871556613690136806169517575963749401295575697842685758918593931708986310947875398617109105583714259602394368861717957832715425351263519621708111160979602793274740145502530059317857897822873614601081058780376973954621914856279833417494906023032500480801109320492075086517893253189115559159370161517807611143866250681479737447521376764212331794546313023598205736453194811139626807987188346064046963013913904938669780074578135932153952809298924267901930849077519262900464918026496448268296845766574187996557169451102885155768254805578921728496117715008465949912683713057225952442242505541045421312907847459607729896181866539361846600316875881472936875105310290676587842269713608820809302846161444674677226241366820227631487838815745505401063671488387118660420056339304123713496760549884421840497972083957548611348157071592378824651380250057444489635081708824899748490839353975831117873930630350543162858130385929497741470984262383658961494980033765884203650400534005487573917801530014565598984808248190090834118218867183106420248853544224827901650622524411107004951743344386831884433266700764702826825929545496702664848131757023460801164951830537917548321426999733318641134378319973629780074190122154592189626256347008325638827023999087258258109464290877658423704841409034670782589400458887221528951920147220881458869102769180684977284626556808411975043012385601089085604482325622701411949986784431178727159399384484664213183098969221151150180920013608966226253194828109116574608687152788141799887606184218150418549785357870557032219296485606131955152671057764994750022649358038172496530345437943992527733497641319461844199813954356864378770742539316867017757392628958417873797128442205241198090103818756433128643419414184257298008339260886860057926804043074103260146906410333359635944719850170751984782064527267200386125147916564306199842633063829506732895837380108072814032074817588889705521312627029968020540715651234258895866653725220330968782904609618116198943202357908662171617501123652233977529825725486328306169934757396132581307100268254159423692967817602429768369996061843700362696503087085470802508491553584594896825118812661372928162037395568638411951845741155805206426238628945474212366310670446646548431491986099410476217882648803109120699773143409356324438401583781862388408150004791661783231298629026619643050067079892461791303312754769402943469693857568324655329319283270989032517511849917012529477663099625890121064283877504678856035045181073477230786036012253547272871898829131708515885811803670985930379755711199810682148344128765668497647398341052537255934588124830176886632279266248237366611234828358364015876588335822204430217732492267778984234579839729376398753133782510828690340270715197778525248556891571952220821194992226933755261990689228362646353212409563930912984917012847355679238502839960308459376516205414335326020493143217934960195700268897703231884283423869012683875035387788639411392757531612833607348491420961347788029372290088843947741007781272775241782478702570164493109846874236546111276669537613936236176389108427363164055809577477967343490992380497631052515507461453783104851998998338729507770872749797226611812572151029822990099239838609781992630453095108260594669584014692826975990500540250709047894491825885317537668324075417318628688990681429190432493834758760381621923598895752630787611544915546394750338433563937248532310187502294124152580009912436351451893707511394892887038365944917979830513117880700451170591483165627385822676206499291631069875859579474897518002894232161084789576622121155102112372557346995027296437701724904368098139737846792851873432808198786377190022832131845324558684247400740722876229804467141785479491012885129523555239686561221739678969737630704093326858321808649680804793886)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11330090839215835893551673057270585455581997568,2744207168643302649344630436679706728081921,1101573983068072052333496283645922953526166251266419202,20609315139056564717343308580268547,168832158656258695461012155314900707844,3424150204695621532447844034427801406173507216791341059661110855182853,8478221260242591014894315539345624589705042123519259899488649713830865151246613678321510700395014,51024525230059290063770277055304643623489486947939633202309639,168831509817235082633918801613632711176,19447632862235581270648880796211977941902305801,1383022527611693834366685714404194089478666,319035328145090348983644942440251402763,20608176152002101293575647372782092,13069882297179592789748806809093413358381344824910690757133,3298179350409077466809254390287,168831509619140497832226012390634695184,121681340772424271646952551760632232412459051362834,168822178829178928835951557833463605782,51023372733545067077726821124252029456413295524510847123696152,15421616716030313229587383343047355268362071102650941999907640535587322430881917938205,319035490562844057473714137451725629982,134834855508421009293425035860466910970545132644895,168822178829207947778547299729746930212,20609394425247961189200049207192101,417983469850057935182691926622460972989450019379888495639469861437,23594858167529844208449983543747379276386773567,13364127456937534062535189980014646410034835362468115393091,766340586314026479831061918922979184138391942430599749,106067228877151385419309278831504256482633162117932760737065542,29856945022911246148011395518868040,168822178829169256986618731030288378441,244587769029901062874294101387013302858,1383022527611862202673033379778500631997004,26936159154215434277492537510373965,168822178997576253388234767523320605263,1393965407066820202623444191013989466024529,168832158973174973033434185309714590290,766340586314091835315755047897407451747061296202918483,36665500714736888615768434308060661900240556475633568391445650879832762976,168823639380556299970306400148026305121,168823639380556299970036177573314308706,1383022529072245182721829384959144191339107,168823639380556299970306400148563307108,1383003253805517246835664551802122111560293,1383003253805517246835664551769135420549734,1383003253805487529021314358940339160754791,7405778778506739466465648824439873679406110004052012509800,168823639380552676882430610964962912873,134469480355001228307602749340150837045098044467818,1101573983068170062295881722587262102155808188144331372,1383003253805507336061795351091943106456173,168823639380556299527746704952273316462,134469480355001228307602749340150837045102071294575,1383003253805507340897646203483254245763697,904025729798185970027545190874478360317352641927817842,168825018762741634224323068905314986611,168823639380596198802232528178721860212,1383003253805517239582109634081360372279925,168823639380555095324401688171103136374,168823639380555091044486785518851598967,92813070812445348142211736496420410109221489126008,1383003253805685604263303298242839719455353,168823639380555095324401688175129963130,168823639529164719994909052310445632123,1383003253805844084766405137031884391590524,11329720558160076381416622918082924677318322813,11329720558159832774582822212690117383711926910,92813070812445350089382489239239810143080615029375,51026070266955067693630646157603769190552917809868625200556672,168823639380555095324401688173250914945,1383003253805487529021314358940341308533378,168823639380576855989118713905283639939,1383003253805844060590840584131844663454340,134469480197098245949550776754133269582820774521477,1034939117892414145271279864582636313236334065271695219193081100510864151336618885333238524550,168823639380552676882790907729366526599,92813070812445350089392370997413528518668625128072,1383003253805685606684844340314642345044617,1383003253805517209356750030012631134349962,168823639380596201753711564579087231627,1383003253805685604263303298242839719651980,1383003253805487529021314358907353006615181,11329562655174797266268304937843867916511226510,1383003253805487529020871564991989939448463,168823639380556299970180299358996933264,168825018762728329251346974334421052049,1383003253805507340897646203450266480781970,1383003253805844060588331322475284781083283,168832158973174974066469839248656640662,7185243773881179638766607068693544777629914747367932096264469777328795,2991152096371856379651057461918,43162067047017856339699247370840735,3023792833168043616936506244963527656610228286960967147080070834377029337247132320,20608176126610969949066064036113058,2297891170954205177217217211043,2373978623799004117017057022099366553987749,1383003253805685599427599785564155706354342,307072276311779122882754238731424049831,168822178829193439488012210474112821928,1383003253805517209358668761623269954726569,875470297838186277636639844393977191085572423430368735104496380587,3424120583003075609473720591566590954575812023204883349710486659771052,168831509876670716647561324345560541870,3288119874385482498208415918767,1383014553704270493783053496288306111195825,11329720558159832536898331718183812847806687922,92813070812445350089392372206339348133299947612851,216848352587651390936684307741023696208567482365548340102280310221123172071882647218006712,307096824131748540686215866,1383003253805517205731301006986618327149244,1393965406418208930963773258531811325684416,140914395382511031741242093691549919937,168826073448027718991157546136606649026,1383073047606709884213315257434905261812420,1383003253805685604263155724290250043042501,1383003253805685607892589514247765051583175,168832159131631299094998514435744541384,37971137020589300609477045115300553,8478221253777206497690469829126665429082601676113283204468291655229468162147344644430293553490634,170161792775662696157023862032029887179,20771703219685092566575273360698060,20771703219685387786538046751451853,20771703219685092566573074337442510,1393965407067295632049543628701017841248975,168832159131682080472982520572223105744,20771703219680811895052478466894545,20771703219685387786522653588662995,20609394425249141996993539603835604,168831510005401971557370130342640757461,1436808116996650826366822887502161017101373398811323094,1393965406418169355572275307611509342251735,168832159131683285857279474628296649432,170161792775662696747193615594253396697,168832159131648224794324896374115936986,168831509757804289637406011715242830555,168832159131685707250135115274422987484,168831510005430986957668634311895427805,168831510005430987990704316838139800286,20609315186207328373792411223993055,168832159131678450153442565347140840160,20609394425254159781601976908720865,170161792775646976431425581960038066914,8478221253775324537201126154089212200360366392178684977825407753645205368870767193771750962866973,1383003253805844084770537568009959049145119,29856905399157254239346446127639328,98526669601,3451291175346832272511659371647846322994683333501932940207391810464548,168822178829197067003412881501126699813,8478221253776113746438592856524273231760013446728296850452536132530617022592038785650449753156455,568963797081517740922893315721615985421124579202693874446496132729220217861742902138497834311818919652200,418007777706226047664017075651938639579518276237516348544482487147,168832159131669987525113295954730429292,30830530399284352993549892046990190,543067527999869334508511982645774845606340755350862803582928923503,7563101007879119864612263139515946385861776646295354458602795647773555,2765983910492311488401770792047566874094452,2613537408164580138876085439894966060854134,1383003253805507340900154960697072101665658,36665500714734678561042072178697267208716479554478155891869353765320633212,707617985767290706088289286306872980733207162617470100967221373822,6228439059869214969006986236851538581253621583811843304319,3424120585413776923993557555572159635526955453063480105154765534636929,168822178997576257520125300448286780290,43162215614336174629461823042464643,145462453670584464161060003802557954675268992900232557778164897735436815918492337516122947483865295750,264591382638181844770621796748432087753508727442894821023291048322443624589531625124113293,168823639489550638737776850527519648654,1677031144848210519088537696811544634076047,1383073047606640530554829533979377764051858,6394115464438404625178625960150183374563303490358526851173794392628760603827330134125915208616275107479502911892789758225624226626409018972130356134,69453588510943373620175882856326387056261672423326498053525933717207062917496592304687993437991054303,170161792854836449482539484088401701857,1383073047606640537809565079360647707667426,4157811709346535724463444952373907703101637809471223340839199092860871929499692006,1383003253805517209358668707597669028342761,2765985240126193182518036291205435040902123,18174940631904644226068457034656748,204985596545651556892991489887617775736952730692593,87787285490,568963797081517740922893315721615985421124579202693874446496132729220217861792422157920888752073234033651,168832158656241770056581505556802317300,24978217695401985777859347374249598188702149621,1393965407067295632052199959847632016681975,168822179037210889926075269159603186681,168822178829158375916372436422018378746,175077936288523308556196481868722138584189284551625080313559841640144070558695046235925499,22828820063753273763954286152707671286020784225143779583846682698498366377444702792703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10345189742652855395763296722090957953192133168324787241657592427809347516322275936888020279439359782715958137688816550523057638496120280740896692808147413935820441423063588751085117199194802205891914987952420966004224531909562540223371211151744376610107243959812829906121698367708785515138108771504872059572942682592933206905015235347271327716634460355217536901952757312652304120655538289153780459668434001350472686519920910566786626218064125807662360815450849317482079943264609719403768756623945278379797277404553295484266088152333589270409416468015170891727590049655876868342900150474582049272116961032403537867366303703410753663165713064583082965055791544926255849754240154660763157498891308922067863541648378704486741720375507285527644588274904741295826897647354922827645121008928353158422140102471092846981293708339870067215847347477957673208972816261694060848767951660176844534976442822666814639185813259849159116482278846679764678146775376430729555387515158465191819730802421216584382916412975384779284712294599146727617051593397461886613380505662303553810751572152811117566911296448914008938165793236698057018221918872736867871154125304816757108175188055654546268648939721482651275719195676071606619182003763908238269035106129175946013181272890959872841218554191208291033687101570725592463442675744264816147767525542272002559501414574070971305122132820026012213417624146407165249209542719542881915230471513839777997733377551645438825334681895787105263176965863525245360502954773387892544972043031240615345292546410813853752338766282350123291802991712538458495053771553783505746501718468449404013778742974673599881073190356757369566019451864015371421249817091299338861266871908258416359577692488543248731090338848215618715149758879462714136792783888461137329220359552838563867900491513036295225793554987283772845739316154272564177155233958996273719737040778797089116609493386473039128302737556692471538861964206234549882782106728601657947310144422720217226404191360213446728103468996196570838801555147938919289353364459072039572103459825221242297444057895509716788115649888182677561885393877738258934199481973068248833299958155159584581698646695399255505687096755053154708140486958014511660104165223288311269029206326041196972921939154273016443312539602217224371808361006717788089976200886911946728352839580381214420439967022657493635534829686045577363135332101941310544229634330863293859279233907826757475865582736404013519939441283501857859580260979402087105613644867234137794778098327952999401196265577361493922224347465586508780822795768642761730397952378300061244646738886128736429157686856669806851476517224864961035966859152217627236057981459822081574012559058935849431446099441840571731424893346827857729345001290945943390441245390425158069205737445981377905346273884550686786534151654383148989449468481022009338853169516061784316728173191545589560985880444613443824846414531462883952933128444018853152855099927289513856233216110272401783768809588870181211940777271016103113884104797432731228703682846606239151604350806695137844081766610350332882885381577108498519801664652389860699408099705567526938304566019035132465522267984151702921798240307756952309561054412642401425484153494112951172882009684583776208230240547068552076526423041068146050333185795084449406246183261500448211257279872886639076956908540943819449627456415760297056142393667489708393061560559091686596126401143119761395836508434985355226742128276173734937801007216422550579908878334402502969360486312529512261818112900729307456858623175650154352648077978566811174564460873382563640549502739797984686155057733614)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221253774656678062324650660956678032048662705727235629722370606295698212617159537446877244418,29856974723799454148540265975557123,168831510045053534237781386019452431366,51026070266932048239896067261910434526328205425044854967380999,993820388254571186013555590194530417098027821336636424,8925191253242001990347982154869843,170161792775608286968239089117787270362,168822178829212781267784062264421166395,200727545010113364715798584118982323519,307102727702548385250946368,168831104169051469424898475055798168983,70912369899418176139506808167615572061877482837310440262970778,93547434852786435526173436605307291697855302610331,5877939790323806374724109312030625136816706094483201909437249545317791,28051029425721528258150527137087488179327089295872951610479694776725777852,183441009316583270558569922485744184765,299351711237810101996870310323865316227684427582516671,92806900830290883207858380308836152635842001736880761841528256,1383003253805685599427599785581749234707907,1383003253805685599427599947726728982834669,8478221264222026838672340128808793980967069309411531004000660457239774529107986149598862380215790,13143442065967976009347410179995981456621161701249907043824,101444192836139696162671030631302046829065326597806864370249201,168832159131677236505238453449811439091,1511636269943413481257941817030631624157897049224654329,2373978623799558762514641496387432740204026,168823639380552676882430610960936283643,168826073616409331934734197732076465660,8478221264222026838634344855433682853680930214955885765803867887392734078085095134629232185028093,168832159131678450891762732253489081855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2256056058042740438722323612647496065219411907563147829478460288457442475571615543919141861836772561355462845059151298719697919061279593778313441399508553690256672805572424005215683205317085857064386851835333347037132132964080995823642066405760604745453015421460775200800544115296440077580689915734882847818525428900489318105832461714911754926236532416391170993413384599696305878293899022847846329900427091217225492296809462495405557373511240447924767397917572732863928995632052754298337120259874069619067368495943193295742543204948886531967080604915005275807546911259895379905808882911595474687876234708873347099700670315395241185991341745344742265342068219147086901321926601791145957569462596726470136332617095441895935527184402960838690571967457570926942705755536355626592558390238113222521782266415944805994397355485817809124726873235842535899912303742930858412849026081780952874224239280152514810515388270750252506367844864078444333620298938353294083077460828394438289294944778355353710652223760075795595745407494150372432813405696554743983362402872025385653707785351419686621924909729915765941142204754837490589883641920538191707124493776638233860340069774665408260591047086475112179631982770211962019032390701044810002442579566015264852485188240730890029891540177357733025104515682993500650708800874496971449500658654695479281441897618388780245037973690917936310449176821439471946273112260655529490831693005370042122053563282137516980314147388649366553901433270711613904594968256197495239364200921408230781265244662242411739479519553882686667014438962116763307025641187551968477129486720364880436478386150864415369276670961899705243766074823223715955653089882077798309348625211100540039099030056327120310304262329209266780839105412848295241606829579227033549722443994986454192582720591654831875680857166658064528154682634304395553652862098776934409230040582713180990931529769881873446682684262853006186228177143115984040987731779747363869265755253583313301669582250868477633795092112249999062734305619323901242693566209196453528714267684840039872341432544234504648105832265480213757335560736284983841386241686481101737103324815318817607300234573937155747609711274761087843561426523807606902788667445861620536855522889522382540844385156684050436956282596066043439703190200960877435727755829396811726949435216753730138918791784047851071973058053520398148619844206040477977073593177801628689952869536012303738587635398397463221374215289002693045045478725930415161444695491903065355497200525923238872563090008242399344880270998656979612243248184034838009447004939813892204581293453091708727923166723413673876449251700938828887810843834898057982528670867487481460625087117944665484850409236408223335293778562944112960225881926105989870259853780755902558245412754525028827822624107725197438581072511260289226355000675059906250359827908723517497560190126321557046012328402835459396170271908078546968706529891549677659503038950361013888)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [168828182818626498469157261922991124041,4991675297235271586599498722948,92815702692438569613800972872754397482008722321201,26936277996459205673998927826136900,1383003253805517209356750210167612419190632,1034939118742665274979996213550099560875470964650533086093475512387598360455022783438629482415,2814984561348525100879254534791208965877681,168831510005430983120709734828658143154,168831510045053534237637226838293229491,8478221264222026838634344855433682853680930214955885765803845955130803626973192221812737559343030,168822178997576255159338432954202894263,8478221264222026838634344855433682853680930214955885765803845955130803626973192221812737559343032,1034939118742665284931872976498710767868467488504168599672220948218225280039904126152363585467,1393965406418169348314883431024238710403004,220672456268730870334405212414583123901,126335341139373211348425915871992617903575772121813852611327980357708244749603227157245887,4660951431434928659819356263193006411526537595566118674370853226005251947847808118867183609678662774087069643,1034939118742665274979996213550099560875470964650533086071543250457147248552109966944003796940,20991059101477171637273711451701873138707370396744736037636271887741628036785429500186567386400378756890460439546343121334271]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1885751685784132071510351113312418677191073621790733658588307720037877248376956433935004723652627513274053582995662358021137824504372768611792274719519407466311806404202378546231959321649483759033599928008699122180910160249111524800350744054815170860342743115570711420452190316340851852759939319617081915533656598746125500037492205206197469647397527393123523887507127191210606872102535673359081258886119904781683707316712406139775080650445777149058000144439864398249861269790469925537606335653995664978410137243922673497745462000453178390933579733103001439281600275634480813447352117240908608542349473286143508771725104212696285142158664501155666024324871704869308116669873999568416250562348215172561648306104562399594599147514586481806754398962427548251292592396508332133937571072178322666951920008289652029226744737770960970761641797109232312916163706184835057495734446310993953230248277020622030395165741810641239767780522159163769615294658187816424298846766441213753421792109632293195192380008436286178391682214222423544118751621273341285690026599843699403306520870123957157127659659522569832760797479093308439294435681279594578051359272322754843403785988421670402557530902456937726339568629381428349742994304548964511627318168547959573327785065405990508099531567583355199035800715331228275366855915039587185073921711191907886116536369353109796624531378179367362296897868570132134411347027587333522097254817657980885287594153690965238993708501896020872476026544230343311298423799782239653800079945803520452933609486679172966924080339144405934325138589029009580369653833333189408792269016403957340986254145125736039965761255826223336567466651354699495189920102564464412070002263594064749099328251205007545866039529258512788646196261650148275889986596209739766905086048947177462257291145012419011745076047205742042167986064417240301128332440212661507706928817665065806081442587080548940611220722384787568993826925584560262526535457679931022719478038365187205103582558263196329986080446504922064092507593627329026939053607233773693656285969073383372872196860391051603740132282763193466840027919378218317876328295523445650792086663035937719224536574863231790845649379206388480273953519725671188253824420024187025620588383767566322259817752819041773112964707299480776030760016314966432687633457732196164432151209540792688813053323061508030611297140974982123499833342098232332974094558873744677810891089147831150524385916478882598794025971002175696921041663996473631839722812793081188245652570994444901469930759981318744510514830304900684319345302554570532777067545463650818501317356488514079410161032508162884133683952703636843656469340799647713807596345285798472780077359504320829324808136091154162203880934425580637871017516523733213574444134151012304988864351267587737685336760523848165552566711999950799680452114805033256675985051269404764850970306608006146120798018857226147041626374305925971460081683085443779723546011818629995081370420)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28050638476866531593881581634443442300714686657948540254759490661036175377,13045727563074243766636091710373290062460365192191005503636,110354703344505121833886088583311677182776330694879,1649857737010914880865760883036222879019242,1382991288968633795905480592009126853783793,1882541481056600776917019833702607224920871906658115015786753357661252055229575473,1034939118742665274979996213550099560875470964650533086080183232429749201725984712835826037188,1034939118742665274979996213550099560875470965382131360300389716839681127050397332605560271341,92811777271212544430101044199178332122809903624688,1034939118742665312975269588661226847014565420295771282886045359428049383346037753068824670705,1034939118742665274979996213550099560875470964650533086071543250457147248552109966944003797496,4660951431434928659831791226130460187132987210299049490171300250461270385764239463986085943273068699643392509,1897367392712025605503229184429086514056246953636578006764317787780200055329534463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 23431884721566095774863306510809536392221166802236097521173141203753540054406999629438460981516497648560523696032406593636021906600285937897874310971646850325938153914625943490329273210909657218224237465243941275267449733236744012676860541972275140370931220191967340449244102483510249631319793022581070596430706459596918437029755444712490844065186330760765289243380250048414148410507101281699682142279840352949719557151378795811782297837840192276553846542210380891138062187094872461738713412108295253783050051146720247071567652262217225523570312226439057246644093709803143390717611958969978301420510654160926619082092538167658115982297600174653396195588795405899160736647302458921670381446788498711570657940039074434230974824970813828232090752160178568627156976798416937656408921819477301846108174082169330607990426740619804789063604347968767962469531352247435661638742190487585460002885047170212730301580235441964239764633450870994778222484770300438319405229044584616462965591382401112987020902731731611760603434975363001565930597563743830499381159114066200066906935973724670353592420499674609546042865805168904485037357736542270039521339218067834126698564756210637389648309157305687676523428770932388112606266503398683074157393080458308042556986328442139635675218992701038951149052100175089869231783579971472072911808306785166503521722011536518070198217709815441438522980535854426473648042164161966954460086610279919084247394140112040964713586277361002108368068244660958161231258461132345366660621762146587218081590368042554828425993067493826196305152357984120204499470341687403729793319136514651948601020742011171474053877227499384547041277454498479791513440215119395870094655332750502645189959200564282817522222070644634849794527526908826263428674300651826220019188653789253826777987395688724969811746989485763508017566936483870795558206343367828361262981306859370645815466716724006756662663536154643402059634259086409150467467673506947479938105161164315220543231433408807375486904830626650494855114295531139496244782097494568364563082331817889019468063986782326109822041410962704848484018016968005156264436483539112845210224994130716545178866233388160234567405040613176742931926895365838189228582787466430840160759570939463011974574550739597958830566666616511242074197734381711165800753743769813540602259286082576012737557500822784011515996721791955953835163229328466229292659805014631616927651188048165125208351873359231969776288069478581228662047369468734994471212006458953671387258720069393076764639731759506684786284321288078638115988726557834654229245888823823113497077313106796980767287314514879314010198110953338709360810847853612809399173759679472287662779366373448700496064453542009599493445556847235221778157613614767691908977847128449792235946998497508860516873118803768720831208629417751823807980021701)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341643391757199706569036877387802181514239567027107612485475814258219548404034417281,168822179037210892287961127111877767810,1496454774608204464511978438566686694120560096914635101026192076157571,1383003253805507340900155014749065333748357,126335341539601336092604647211741406194980362798839164357157539821282132381138810050818694,168823639380555095324365650577991119497,760352448239856036834989017337384118256160629235036968,66292422911420253466660680319911802408224197491255775827440442,8478221253774656678056896675500733231507743722519973433071962562404598765344851123159902692946770,1034939117892414145270617269958585599549285122377926444466792304981030122722760133675696894806,8478221253777267287619126325235154669953817434488097906924536503760838983205918358934380683047767,20608176137494549438952248627999576,310731421695004396854719321,22554891214652225171886366141821786,20609315177744699738278244153963355,3208860277881356726794864145244,20608176126606247006052059116122973,168832159131685706217567807109422560094,20609394425253568891312056727122783,1677080330746897808249454311946304472363872,204721720061820352868197527694114861921,2373978623393385640343621490473287648981858,3288105365504759704776342025059,20609394405905148201473367168988004,289792312475454695394662446327171527525,26936753379943024444913925890683750,168832159131631299094944471240216097639,14117646591067907323718016650294120,204721720061820352868215544292989612905,204721720061820344604002128479174407018,289792312425955232286144716545143223147,204721720061820352868215542090207736684,204721720061820348293423014013020812141,1677080330746432269039729000787013244957550,2373978620878366844653783003944016577966959,2373978623799321053848582509299845710885744,1677080330746432293219573756853074242188146,1677080330746432293220459254611807829111667,4516306321411527541329448153973,134469480354989264200866245562246454287862091002742,1101573983068082950009949962369633535029976870865351543,760343678694656274969149359746295656466044981496001400,11328967386510117573636433917624850421832984001345413854075,168823639380596198802232495192567722879,10544329669584195406560440157456293415027963551501306049409,7171763807779978092376840208618866399412399752612641037345428909175682,168832076863005829582693676738875405188,36541956938209240966414832803206215359824759206822,417983469850057935181264493794212225540240612219854862308784321456,69453588510927458608751629977648289402265869092071483372003090456568567449164652229702584389083444176,168830130405317431198851884505102857170,743679472034058596534359470927761537281184851255828147445341125132648236971620239299277531007961614365659,69453588510942875629080333363555106251958420538114597512677808235809221832448340174109972923724968927,6228439048540168537834972018672917453177472995074662052832,8477720092691370767561495473556127201242765566202300860366754643889548029717222120701100111803364,875475120368854728812524486677022860326664030101299977468571136997,69453588510921987506679152844503368869931434150890608029817434567834210324931573448451607110407533542,2460580100957180614402222996037985062960146643864877692379957182202279046494139375,20991038947353858908372267900139234679917874777771551711698562461825500971777384626079684161203468058863157766819546438677503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 702984195046075365471743826818346413158884770207250595124405427155442227413378268120542026178112059215269031825465535968130955525032592325908596837592153465702674390763844436993678556866327975012335245109109574312150964262365336681873377419609856058924465718522544453538993151795014194419090257231726858738673956831275693328671372265301933030670011536400819668084490832494684856530442707977742968401301022332424406051258568884082597431807872275393897598093480413214159149362715051106913046478621557597211180820845745543450229075272193421100029727512235414627708017937244746517392457312704845164079542983044610639034345709571834165664133125103876948677888571450117411831371606826555770923010999236761014727636891125361152711720217633593526202634651813737430826171970539948760238654152122291670008173250800817755503017775215405793448359627122628006128312145758977604262950916726477825405826619438007931910516162329331045380728072180174998865125233568990892578731565868512930344943144125843398284987237205285552264325155651981253615628209570902521741310441207453899321703942421272630792031463582979412587420212190919009487585205850946502589701987393247996015770924667688458340469806560599142909478270072156314687925797603412759875236650407434729952240477726830054638214834423495728473248176410008700241093906085254168796681267005105343516416803196282998390039242575942316133497071027529269587334966249638520151456999615449015013015016059903928694071856861985838027771010638434139965661410296567423486111140829541028280638311042526606025138744930149305298314889195294078104113348841356798402130380190214662851935429047394416929023342614118739209405735059514897625528433892461970960682296312854039310151227140962350366188543398447458647358404836173584216995367873601034093623049764379729859987745966935562680164351604203808133374101141040508086194977823297627447617730749422948231691788564215491578282816744978735725814512811858164516042972154432971406071345697458910529030881336979645514125456997395037171181909255157138345260352239432977966937180232630245672555936212179242146307452660872785727154707821254338971130051173968009199801730618889231915067740718737751463186746665299846066909122631012401463806998005231969391137581355102731262385634348145937671260662998842026697027145704366947831952524605000441896377271265396053850809569960440079325933155483488696050507734294361292512353580274136886119887302579116027487152748626944024631274237188512139035899050540343437495154452768351783076316560816616530496144152816164364207060160089796761978631943745082623301182331650213786382849200694754497409908847019642402628498809192237998721929187885667472755634809073532682179884886562939823016283258602764300842549619997876709936128298570914616620380184217130459125194054467527057822280634810224300427511856315637499410897814221200712809327084013756412565085003809338707199115904367655251494612799992766083627649675299574419369464566343283634733059167438296025433299690456424259394652992350109473232114245863251833257020226476269171418088)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1383003253805507340901335606369778986628199,307103908438293086831129737,1034939117892414145270617269958585599549285122378283283627181441461761528176879413620025439407,307103908005771600743118000,307100366230909448509207729,307100366086734873920550067,307102727269976308743156917,307098003408192809157801143,307092986200174892568491192,307072276311762197921279633922978165945,303084592106530002798009432010026923194,307098004795407048041182396,307103908150027526307329215,307102727810516029052236992,307098890167084796155802817,307101546678511734867899586,307101546498235808377746627,307103908294173500708762820,307096527830902052632147141,1393965407067295632044524763024158927271111,573444107586081785208238722341718994087059694141090307545357437920280610607768231904292896855648739898568,307072276311779122291449586858930353353,307102727269976308206286027,303084592264995999232014138316289225932,2989209138729742555088769511752984581911757,20609394425247961044981484487980238,1643335102943920579979306351950993266634736037773194447,2613538739745662274538843861062814366381264,2515536087545896471598942485899774733333714,1034939117892732813243817368549820759554100330942274875436171755125555373214447126658479666387,168831510005392297198487480374837654740,1383074375049269231674602753784011968230614,334986064332224046161556641641713120471,2613538739745424579170967214258515662484697,1393965406418169316882516126356416142685402,2744207168643302649344630130307388179494107,170161792775662696747049456413094196444,2613538739745424575536073674415366086276317,334986064332230092562046549021969102046,3451291175346660630016099581965085874220305091204700976399109490750689,2613537410111780534473065418492716635272418,11328967386510117546375291759596819968108669838618521908452,168832159131685706217063300582568539365,2613537408164580138869001782024896369865958,43162166088271974650792054753637607,307072276153305872301446306872255001832,30841751207374640689096528953671755782264056248107571574252528073161092043782752187631,1496454774608204464511978438566686694120649229806684705997785888044273,126333884189578896152409247773209481904286283681444168438715456179569030188230506799281405,2727365079750083902564220491093133217913155953081364636649846224456138849467348225,1089500885405517821086594610434,134834855764321989199775001283829859173114147091716,52790892414577162175742260520430475244184523623371377122221065510440121605,168822178918348095005860958455621498119,13738642069474773534267577648488332963563746572,418008580880991073283141789010826659569981981391341247747705419024,2613538739745424582796712267928235168707858,20609394352709459542370817854027028,337644520323735848286944739675936797973,3054543357803595898427792748584250841314582,2744207168643302669896369009772262787527960,3424321346611913367026851635246849185742292498462441917735360190854425,58751817153662336912583505465256599381910652964015926937206561927576237339,51026364365391015550446123857130772993169492256353967795189035,102048707187111410829067962472481242831152263570391252601287983,1034939117892414145270617269958585599549285122377926444466792304911700642753302911721958126901,8478221264221176587504635476490091339719604029113613516001401592916160049179783582780468555265360,58754782876133629079013097143631176141576947254976679690386999193654080851,69453588510921987506642097565702006632511235707678978382031188436143766629988859723455019883767641504,8478221260739914006751209712289202103269942625270123824158143575264407321700517329986939619751330,56100818633010489131992751507682484528808096180901462921989335085508638135,51026438095824105625530523141089764077546208354486031219045816,4660951431434928659810403898428610016434630206988205102395488323388832433277547648024810597707055375640016353,312791155594331550295990308903184163357305630705469950886858131104872166437741043100540904740058324186861576495674879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 280993205787825110521386601364298334962004954652525605447231916118750222655359439853256957978640635854654128209124816631038779560837371155346371901904845004147771585306696156904568473547261041820543864174524269726961907782661226764784142285218140521460063007965109576959452603053341947491194771314973132543127628172989103888125093219679468522982066130167932647255685357674733706002492891521329158175002926525012069708965924602531676735174370870389656330691969697647623052723400021857482855929843259487593100230659332714063835355861952737329313462911542914343853364252201785496501635745217532365413648747246557911758515927400953748399509397662880924290502192887853747718440035437029679934003494622988860905019088744773102433423081080997127774149431850321343217988734909073293857440166801941215932133713656908755119520620449187604133396898354723705663700685232109605756411670479302309491425516911856960391795295034743785473799110663491441015637616541040747568137855269313146377627462764956725628626621103329225859098587336671201825760132134574811796725554469094782132731686610689729955756223615792261207564833716174116928743739557124270654077323771896376259742396323303258572100576660040925076007672789399989367736643818363847292910805069042978253900470285818252040216931251025397653734575845529052973305609784618158407958333086599157515784714014393189840511748810279966872807595406468682598908517046281138029345046857290305603931662449920331438043005734392689841014314015287998782389971096419769156643588774427700034977940327576489875995081589434307470085890163642460509194275866413593577968704889393482619117059449103882758762341289181598263341128149890925001274232426651001490299752465176245678647162391439874790546004467737093777228364521429758470978573496680574513561794623997084128863964896738266932204128208448916412457342757561553973110206674898988495728024632532062206911260299560172572457270201959215246572350779342618974511640964936313748317278406014476401940428501468198268890791734346531040719043647282303601037710426168193292254986347309513233724011490400765881136877374564088716943110563668420398290394109955203055315283233621308636275140202189382316858905291251917642026914719706579168773789836864849899013401071888162779576620470762147065679123526946537547446702653815430272447560177131481624843269563698835984358876661679927696494591959150244421987522597011364520230362581365266392195431405506365040996396219944818418387293748667072773778255170366129878002404139849541048028187652710610211194198948770030216674031329649942922810611306342543209571712689403388427566410506488994011142953516271512501652507910268579697132333622547702110981252007812749587453007164879809143124602284992061576648081271077213204801627242646078736522490717965776205884833503204527355883104441920333712567243224822012123513268772323906171394605500763220263126352928972675432817529640995595983144746127174707206346616759391974940886183438218511597891389678096213497181118541816926631943046661179215790981389651004006988214460577694178245745754357230090900437996562432099190721529756931582522452096254722006232043882032)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [875475115072167010579584990800247427316892825760860527772941006534,23079924642608601043260008345605902200235740283495446926662486141823142920112430126290686712050431303138341892321498357057511624509503194,19447632886164038073127586292384290693436323548,851498927094686769632124466640163144516613991864129385194975548126669480443806125649622299895008413428031720383685188034770608665301295493529455372680673024,1043088755224551934564171352677368576565812390859108443645443011912081221771514297416388491012,95710906790598502039172992637383849736,93547434852794413247135461646057892582339759453963,760274131601709988334827297169844956478495599567857349803571951375,1383022529072245181517035870237192733570833,15421794621533366222241778224089527123410688818217671430317074034643818716298444125970,875483956811400846838029216082968430785721075662771021577375004435,8478221253774656678056896675500733231507743722519973433175424354307205285561237681679623323236298,8478221253775263828798244100055745967175778163199893859937738489379408345577910532276408499156976,8478221253774656678056896675500733231507743722519973433175419700629917145266456623177947131525108,30411136949495959177585681908476853463376296826287698811951376420137828830810862372032414090088421025152357133793744692295679]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5369995575795924656057081927834711941943072262930446907152782858737893363403183624178371508532738041731591317811402649117636976504654064351904825835480612084444671607121018605984261123964331644186065984591973764549213406220095769645026258134471755863878165282401656905986845089198833418320799792265411162070303242172415231472688193425901943798314161932385302841961083774498270427863238918668568616148015539422190419552907324661352876200787069940285995478842706908266782320440629136454208388603017447753060595609231300416813481376533028935623179166211874536857125604695056526554848580933334282178515267344449342781070136085251283281504771421575050433800597377376612641285907108813607661917265027973858168508111125935091742838098106415327192175340243483694788705725443111457446656950439275915115782536525657362599432403165077344922183345197858027515941936191266351586840622170844482959811888300968890750922347849543764775175875990858098824629764114082648753342474834233779454894881956567558425316395274482739816460789197306044538706167117658723720604645116355364075881786972269355896153899638296417847868876493387259528743241367053756727690916672876476612669588547231191595942291171633808019184898845990954957050776676524003022248370445371748864351582027963507248256110845351101630767042658716371085582901164096782517020695741399643501291120741402727195686490058890201987647619290176012911169986120435978136676886504561523872846067821776718410109304807284787150667144255789283830959143632025882384441002732849335213689555163476771330708902861620582280626582042012574897808541141812526506801591521455035200167171673947526444068374474748274295323202163784013498886222748668821455476301835764258317663433194396811229054328823537524854673644922372187163408084661576817563657271761741391935151912292561379584214013493300658744104245438089031340577266974168337741510766399120730312250676816894369263663239325958172042652749215276453669577449380219277637023784574843683081574366580041209642826911991704947234157817094194726499948068314340761182657595636500996879228886858580746326057856940387942803565673393933142838302326944965266821464184681963325662463330991727509779786714363813213682357224996214929618730412736939156036159852693576596204459866275048570067515059982324040127891295266091645206267518571342339175741193672059905325709475558268098946942182593205194807255975411039953283894124441115351817404063879544659048990063525818467056361266977083960289051264750628067992172997943601498860542079509903196543309851356275977465969726430631552139781027767763951032124557177356171752737823300591597436503442326950076767519568826773684359744328004758093383661795920739989034829150474091311659170107969771547868215159249367598089295886835983152347177299509612440942763224838845405108694965103527823504171378949862698016074663392045124335501565935969891575788473005)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51024574356722487744462936791818683869790189358022665596680202,126335341539601336092604647211741406194981094040274224177669584341093548958867601815091216,7577418261541774074644790282526063609007125014035646494870,121681340772424271646952562644358917959866447411354,453172977752286715041061331028315760803001707741432824998250547885703241127097237382767112293317842326498220689176863,1034939117892488260351348156745086177633761982080888769241850202212153197526060484731483568428,1034939117892414145270617269958585599549279129124864135977788492725198988348869002656147945865,69453588596499881215366010278614487653413755652687278142203689996152878899970227608035206915711678973,168832158973174974066415780652715031039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 798384368392597877107273156269206526834819291905811956007876305454248727500024040462856830667303829524823202416003464818924191590577993360931505960930606688112457676891317303938191244344260680414206403012462023759946672374091843602715066459200435194776585138674283501461147466363677156845675651608609663820959472668011164007422512206959390309735156676704928436869567608134898451457913541102102175137933773387386270887990444619230556491659043745759676387113523170359157231315987867601228371899205032745900922469612988297044780415969772008059782694045157827859358130958533423442180659003041767086511326515115353421371839684006110964279388183409126004317689994003087240731488549799236572829302914704311832022180326825842174812979830919685295923389869291051435128432704707144214507719591644882680994479571729687827014634233673865293926738014707925841319256385606436094169938050063858894059526355870263993535922000830692798368835800096687848773187150342359638768663076788414555721803072703153254068599566244728993674112523235532705741737423787391999657340873126551240794510400191481877461385298972144518426837692485933112161131861359941136374106062200639560971014477461729551019938349427801024899866006526341802271445270826153783665999247509299941077310352780844635649940350808414529719933726446087949942382850051759261041723044981527760273967039149539075321324417887694436663651289938676625005013956335713444773221342653742298346023874117257173111290754678155060651614043224818535679807988525945360408514759196487286156879989257649156471839485550450653833220116730790791866776342108216392819435338315250101093875102102323296612591493056530158095706384653096526675104582437205352761446098686137367064700195094645027931024168022879086796628673584731229337237350306588487257690343332424410482610441912017166322853495333204806714966327090723391232202778540011492165725280955409892424159542262219471491443431165407333177598577993479103616752732414377755703114327222715650972090868379754363255574092666798625631284258489110143784774462227787500565446519580466214666140453028876179128094277424063117646395408549573818652948168127897014434155897606745308716054579726713458908384272621825600132487706881187821427015234872317954974752519937745351477992156290912233013901300847428422405850718021131830464065864930123444771669633203414229333894124969489930766916051281279339062080800637028787907724391439965844306696823519294541422054552736175273755857457757271575085859524175968084668535514244949813421319768697362726823755871016206181760616091296884417966905762665391682080109742997259646332257949011800902687983295722080635903288477323383156623448262656938515290646032718853230209253256511663934487977149003735132843413208160706137155750936562905468698523107682898898844922743140741945365624767853559002234114494432232)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341539601336092604647211741406194980362442000016598851134365869017132414904744131195,126335341539601336092604647211741406194980363200252577932087989932534317726764327824898703,170161792854883598031829892273407670929,8478221253774656678056896675500733231507694625790886288311641497295624604871288384708829715217045,20609394343031116973591694625356438,1499384813923721360829668631316514067940075718832169354692375661006272640948987594980081121954,1499384813923721360829668631316514067940075718100571080485462267949614061332628263662828763824,73925378615660127573361110188738970793397308485404826311867062,38182514079264163218988594153156010210330877823682414494382235245314367947178330697315706889608630777301543533275,20609394367216569377746364729277224,103942740123863131058608943681660540102125731428726731591183538589681333061988052447463659655152394217289028367149070805025709065588536957458198319708970,12282960395663125387916645427744883244565100282679878291222565376887657396402372321620010381458248,12282960395663125387916645427744883244565100282679878291206231823275452350156130340463285507308413,12282960395663125462031726158631669745143184765532834315964703843896592346840128772721553975655294,12282960395663125387916645427744883244565100282679878291233454412629127427233200309057826964225001,173312846941681960256075172707730671094006584362918524491544554626504010106641188590152180832191422417067624919297000911015099391]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 36215707038758505810122004107250705082122420571003801492506224986872619096921723464139518700387901068429564446474325346848654547967200226831738747619855080061703533891891239395001133473720900997915287389932613006395139337826545181224048258938112233304092644831536242127560154088222198564179176536047808386044151399573937385975757451851274146443214773590748544764157369373511180891174851641689950845104863624708505543024561040952575673163531200461568640770527727965718030689278716083970487688080853768478073184797644110514248681937812314749880099070239045358410688875658650064627595258389606405288176382123241969667837568354961932214037605798088637081552660053252512039056658017177106526596738663772794148724776271615154614967864895753874189317918872078179725483556246277346528775586101375757514096741377043483440729015139845340269281348253550201511253416192785065195474358375365432898439586573816820624136050906345957998269608923015325456528248939984544528302073299981455686574875142288385641245288494775461176835507026073134075934940761444791761280832906945914772040069614146042780923525089291110905169743901581636850278624310073436153064915031779644432355096074192886349263596479119441478004028512826096431009615835315240765707688893755812983147365040880596725054450539159966270700233492095283393984331952732003774897506911512043184413721271582451949670930130650266999991321548388228603481919331024221285771709171077339707058267849571400279141209830816702313859685740447543688121936430393760228531664994720003762800097593974350002647139788675170385552277700378752023953412752011170059054349207820210170580828965402827288911594068164010420403847183727510398266904228562732331221397626745320927231798512001414534014912359820201580571998236721074056020392899497397147190491308039327760125045790614370737424284384252978240837199991300196458060576313962300870805326192749906798817520392141392135097353365693095844089249427589280624963171701287332336669016603357750483018045773039482377880453046281404046260383466491500643785641059566041344893191897355148797738522951827940532965747372269146697953583933690013264304465394504790747895476668898949908346197089355835599292750566594914870182554579223152572117387924577712569848454593093148855024552961338694976754627984444763224004483048458622140847148916863118125091855907083653161886388732448400781652586311222654376191427447154349289351236408784738029361500897758145864431896162034209336997241462862235486965290099383243072899500463893948834394574936671588485104680752043951533394110050467366791523076942128613528785530679419274938273185723579034182998592881238302738516307602887762013539471272383200971945540759754673807716137031270730033135750373020493331886932343155214902588017571704007137564054607069580210594129985401024267249644068211179794014225495647470932093671569967399608480)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1882543288761397243925998318370303603931968844562768777422406999272864805189434837]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 470 s22 15360 (Replay.Compact.unpack 470 15360 19176783743868012472767353628753498777612621973516696445039055533094458036308793027160627156678204217126181696966481118815097271963899049016566492237148039753780748302080584480481739903512362537090424588249366495211322416816297388875924774627436480903277455154454897948325642008063630155207638481973524433977379932004565279219899195091217500889668717154950882660298937715230284696171551425124319789480017654198623143131436936983904463364477715487534428298350113899495026817183723502238538596679671176686668493340464369512557192137713813220789350909388605714710838173917198047416324280488524144994773080818614427692095425595512524624350321772002753197379261368214131907253095494699652386202641406032696539463250169854497981688528003754354042554759272733192905163086981401107682962064326503889693958701786878603273499238093796658633712689601011846510203546047248350778806241717506016233037734502448491690142339915556734830577815988634502016591798125317451106991333940333116964079149047349982139388410818323330600676366967890622021917242043363554599525215784468674067333765737196931442727959468471045670099686686727997638594005390690757949175004459559937502253900707240845044438930151204398589727131141156754649880037868073789054024245071571442395692054811759239388229417364113131481185420611686526218189672801408016966552206342765619283399900243009578239120351716353970939016630482713659448576899901857383433926532792359372421746559793043257340150941461958021481875105340941426829865971910896557621181282502647064298314156015415744520184752970039587468992347036798330709214648014160619638654451113492442197542770786416512643780460201693482609672353922160962725937182238238213514148717013678258285477556265444973186953994671815803884304560438270013918481224702008132822512445700363677553319782199607538726796719205133937505138323322186147500173405777976827890885645242159653674613961742611706802063749825893857581220684071992680094791365250433195004818495076978424949329098730822459410413975057255968277003043516594421883007518815620024886810063247991654727576396306214381839353996410450469646701389093862223499552107914400898441537874150477176325670120643675635757634620409232751011272711730494360751149249059733635410419526917629160491386317809403109259503398451321457180635533949927164185251191728452743042799928543762556704813600617052930243740182438618346947637244503482150002266548848584526723161924660189848574824471210628062604140064444355238895386221782997748836426455018485258967530986172214160475575757897197168243302426118952959636471356997360882827062699681130164909089805996325919817)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845871583561350768186849044393765141941429874327560 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15829
  rw [show get s23 15829 = 32566525313674753300090599845871583561350768186849044393765141941429874327560 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845871583561350768186849044393765141941429874327560)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845871583561350768186849044393765141941429874327560 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845871583561350768186849044393765141941429874327560 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=99 ∨ z.val=104 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b27,b49,b52,b61,b63,b65,b72,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
    exact eq.mpr (j5.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = false := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b27 b49 b52 b61 b63 b65 b72 b76 b77 b86 b91 b113 b125 b127
